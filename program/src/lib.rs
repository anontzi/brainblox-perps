//! Brainblox vault v3 (experiment, not audited, not deployed).
//!
//! The same gate as v2: the owner wallet (Ed25519) and an ML-DSA-44 key both sign every order. What changes is what
//! an order can do. It names one instruction of another program (the program, every account with its signer and
//! writable flags, and the data), and the vault carries out exactly that instruction, signing as itself.
//!
//! Instructions
//! - 0 GrowVault  as in v2
//! - 1 LockVault  as in v2
//! - 2 Act        accounts: [executor (signer, writable), vault (writable), instructions sysvar, target program,
//!                          then the accounts of the inner instruction, in its own order,
//!                          then the guard program if there are floors]
//!                data: 2 | order (165 bytes) | ML-DSA-44 signature (2,420) | n u8 | n flag bytes
//!                      | k u8 | k x (inner account index u8, floor u64) | inner data
//!                flags: 1 = signer, 2 = writable
//!
//! Order: "bloxvault-v3" | network u8 | this program | vault | number u64 | expires i64 | target program
//!        | sha256(n | n x (account key, flags) | k | k x floor | guard program if k > 0 | inner data) | fee u64
//!
//! Floors: both signatures can require that a token account of the vault still holds at least a given amount after
//! the instruction. The check itself is the guard program, written in Lean (lean/Guard.lean): the vault calls it
//! once per floor with [token account, vault], and if it fails the whole transaction fails.

#![no_std]

use pinocchio::{
    account_info::AccountInfo,
    cpi::{slice_invoke, slice_invoke_signed},
    instruction::{AccountMeta, Instruction, Seed, Signer},
    log::sol_log,
    no_allocator, nostd_panic_handler, program_entrypoint,
    program_error::ProgramError,
    pubkey::{create_program_address, Pubkey},
    sysvars::{clock::Clock, instructions::Instructions, rent::Rent, Sysvar},
    ProgramResult,
};
use pinocchio_system::instructions::{Allocate, Assign, CreateAccount, Transfer};
use solana_ml_dsa::ml_dsa_44::{PreparedVerifyingKey, Signature, VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};

program_entrypoint!(process, 32);
no_allocator!();
nostd_panic_handler!();

pub const DOMAIN: &[u8; 12] = b"bloxvault-v3";
#[cfg(feature = "mainnet")]
pub const NETWORK: u8 = 2;
#[cfg(not(feature = "mainnet"))]
pub const NETWORK: u8 = 1;

pub const ORDER_LEN: usize = 165;
/// The most accounts an inner instruction can have.
pub const MAX_INNER: usize = 24;
/// The most floors one order can carry.
pub const MAX_FLOORS: usize = 2;
const SIGNER: u8 = 1;
const WRITABLE: u8 = 2;

pub const WALLET_PREFIX: &[u8; 19] = b"BloxVault v3 order ";
pub const WALLET_MESSAGE_LEN: usize = 19 + 64;
const ED25519_PROGRAM: Pubkey = pinocchio_pubkey::pubkey!("Ed25519SigVerify111111111111111111111111111");

const PREPARED: usize = PreparedVerifyingKey::<false>::BYTE_LEN;
/// Vault data: prepared ML-DSA-44 key | owner wallet | sha256(ML-DSA-44 key | wallet) | state (1 = ready) | bump
/// | 6 spare bytes | next order number (u64 LE).
pub const VAULT_LEN: usize = PREPARED + 80;
const OWNER: usize = PREPARED;
const HASH: usize = PREPARED + 32;
const STATE: usize = PREPARED + 64;
const BUMP: usize = PREPARED + 65;
const NEXT: usize = PREPARED + 72;

#[repr(u32)]
enum Fail {
    BadInstruction = 1,
    BadAccounts,
    WrongVaultAddress,
    VaultExists,
    NotAVault,
    WrongDomain,
    WrongNetwork,
    WrongProgram,
    WrongVault,
    WrongTarget,
    WrongAction,
    WrongOrderNumber,
    Expired,
    NoWalletSignature,
    BadSignature,
    NotEnoughFunds,
}
impl From<Fail> for ProgramError {
    fn from(f: Fail) -> Self {
        ProgramError::Custom(f as u32)
    }
}

fn process(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    match data.split_first() {
        Some((0, rest)) => grow_vault(program_id, accounts, rest),
        Some((1, rest)) => lock_vault(program_id, accounts, rest),
        Some((2, rest)) => act(program_id, accounts, rest),
        _ => Err(Fail::BadInstruction.into()),
    }
}

/// The most a program can grow an account in one instruction.
const GROW_STEP: usize = 10_240;

fn grow_vault(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [payer, vault, _system, ..] = accounts else { return Err(Fail::BadAccounts.into()) };
    if data.len() != 1 + 32 || !payer.is_signer() || !vault.is_writable() {
        return Err(Fail::BadInstruction.into());
    }
    let bump = [data[0]];
    let hash = &data[1..33];
    check_address(program_id, vault, hash, bump[0])?;
    let seeds = [Seed::from(b"vault3"), Seed::from(hash), Seed::from(&bump)];
    let signer = [Signer::from(&seeds)];

    let size = if !vault.is_owned_by(program_id) {
        if vault.lamports() == 0 {
            let rent = Rent::get()?.minimum_balance(GROW_STEP);
            CreateAccount { from: payer, to: vault, lamports: rent, space: GROW_STEP as u64, owner: program_id }.invoke_signed(&signer)?;
        } else {
            // Someone sent SOL here before the vault was made: keep it and take the account.
            Allocate { account: vault, space: GROW_STEP as u64 }.invoke_signed(&signer)?;
            Assign { account: vault, owner: program_id }.invoke_signed(&signer)?;
        }
        GROW_STEP
    } else {
        let len = vault.data_len();
        if len >= VAULT_LEN {
            return Err(Fail::VaultExists.into());
        }
        let next = (len + GROW_STEP).min(VAULT_LEN);
        vault.resize(next)?;
        next
    };
    let short = Rent::get()?.minimum_balance(size).saturating_sub(vault.lamports());
    if short > 0 {
        Transfer { from: payer, to: vault, lamports: short }.invoke()?;
    }
    Ok(())
}

fn lock_vault(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [payer, vault, ..] = accounts else { return Err(Fail::BadAccounts.into()) };
    if data.len() != 1 + PUBLIC_KEY_LEN + 32 || !payer.is_signer() || !vault.is_writable() {
        return Err(Fail::BadInstruction.into());
    }
    let keys = &data[1..];
    let mut hash = [0u8; 32];
    sha256(keys, &mut hash);
    check_address(program_id, vault, &hash, data[0])?;
    if !vault.is_owned_by(program_id) || vault.data_len() != VAULT_LEN {
        return Err(Fail::NotAVault.into());
    }
    let mut bytes = vault.try_borrow_mut_data()?;
    if bytes[STATE] == 1 {
        return Err(Fail::VaultExists.into());
    }
    let next: u64 = 0;
    let key = VerifyingKey::<false>::ref_from_bytes(&keys[..PUBLIC_KEY_LEN]).map_err(|_| Fail::BadInstruction)?;
    let prepared = PreparedVerifyingKey::<false>::mut_from_bytes(&mut bytes[..PREPARED]).map_err(|_| Fail::NotAVault)?;
    key.prepare_into(prepared);
    bytes[OWNER..OWNER + 32].copy_from_slice(&keys[PUBLIC_KEY_LEN..]);
    bytes[HASH..HASH + 32].copy_from_slice(&hash);
    bytes[STATE] = 1;
    bytes[BUMP] = data[0];
    bytes[NEXT..NEXT + 8].copy_from_slice(&next.to_le_bytes());
    sol_log("bloxvault-v3 | vault ready, wallet and ML-DSA-44 key locked");
    Ok(())
}

fn check_address(program_id: &Pubkey, vault: &AccountInfo, hash: &[u8], bump: u8) -> ProgramResult {
    let address = create_program_address(&[b"vault3", hash, &[bump]], program_id).map_err(|_| Fail::WrongVaultAddress)?;
    if &address != vault.key() {
        return Err(Fail::WrongVaultAddress.into());
    }
    Ok(())
}

fn act(program_id: &Pubkey, accounts: &[AccountInfo], data: &[u8]) -> ProgramResult {
    let [executor, vault, sysvar_ix, target, rest @ ..] = accounts else { return Err(Fail::BadAccounts.into()) };
    let fixed = ORDER_LEN + SIGNATURE_LEN + 1;
    if data.len() < fixed {
        return Err(Fail::BadInstruction.into());
    }
    let order = &data[..ORDER_LEN];
    let signature = &data[ORDER_LEN..ORDER_LEN + SIGNATURE_LEN];
    let n = data[fixed - 1] as usize;
    if n > MAX_INNER || rest.len() < n || data.len() < fixed + n + 1 {
        return Err(Fail::BadInstruction.into());
    }
    let flags = &data[fixed..fixed + n];
    let k = data[fixed + n] as usize;
    let guards_len = 1 + 9 * k;
    if k > MAX_FLOORS || data.len() < fixed + n + guards_len {
        return Err(Fail::BadInstruction.into());
    }
    let guards = &data[fixed + n..fixed + n + guards_len];
    let inner_data = &data[fixed + n + guards_len..];
    // With floors, the guard program follows the inner accounts; without, nothing does.
    let (inner, after) = rest.split_at(n);
    let guard = match (k, after) {
        (0, []) => None,
        (1.., [guard]) if guard.key() != program_id => Some(guard),
        _ => return Err(Fail::BadInstruction.into()),
    };
    if !executor.is_signer() || !executor.is_writable() || !vault.is_writable() {
        return Err(Fail::BadAccounts.into());
    }

    if &order[0..12] != DOMAIN {
        return Err(Fail::WrongDomain.into());
    }
    if order[12] != NETWORK {
        return Err(Fail::WrongNetwork.into());
    }
    if &order[13..45] != program_id.as_ref() {
        return Err(Fail::WrongProgram.into());
    }
    if &order[45..77] != vault.key().as_ref() {
        return Err(Fail::WrongVault.into());
    }
    let number = u64_at(order, 77);
    let expires = i64::from_le_bytes(order[85..93].try_into().unwrap());
    // Never itself: an inner instruction must not be able to start another order.
    if &order[93..125] != target.key().as_ref() || target.key() == program_id {
        return Err(Fail::WrongTarget.into());
    }
    let fee = u64_at(order, 157);

    // The signed hash covers the inner instruction exactly: its accounts, their flags and its data.
    let count = [n as u8];
    let mut parts: [&[u8]; 4 + 2 * MAX_INNER] = [&[]; 4 + 2 * MAX_INNER];
    parts[0] = &count;
    for i in 0..n {
        parts[1 + 2 * i] = inner[i].key().as_ref();
        parts[2 + 2 * i] = &flags[i..i + 1];
    }
    parts[1 + 2 * n] = guards;
    if let Some(guard) = guard {
        parts[2 + 2 * n] = guard.key().as_ref();
    }
    parts[3 + 2 * n] = inner_data;
    let mut action = [0u8; 32];
    sha256_parts(&parts[..4 + 2 * n], &mut action);
    if action != order[125..157] {
        return Err(Fail::WrongAction.into());
    }

    let len = vault.data_len();
    if !vault.is_owned_by(program_id) || len != VAULT_LEN {
        return Err(Fail::NotAVault.into());
    }
    let mut hash = [0u8; 32];
    let bump;
    {
        let mut bytes = vault.try_borrow_mut_data()?;
        if bytes[STATE] != 1 {
            return Err(Fail::NotAVault.into());
        }
        if number != u64_at(&bytes, NEXT) {
            return Err(Fail::WrongOrderNumber.into());
        }
        if Clock::get()?.unix_timestamp > expires {
            return Err(Fail::Expired.into());
        }
        wallet_signed(sysvar_ix, &bytes[OWNER..OWNER + 32], order)?;
        let prepared = PreparedVerifyingKey::<false>::ref_from_bytes(&bytes[..PREPARED]).map_err(|_| Fail::NotAVault)?;
        let signature = Signature::ref_from_bytes(signature).map_err(|_| Fail::BadInstruction)?;
        prepared.verify(order, signature).map_err(|_| Fail::BadSignature)?;
        hash.copy_from_slice(&bytes[HASH..HASH + 32]);
        bump = bytes[BUMP];
        // Used up before anything else runs.
        let after = number.checked_add(1).ok_or(Fail::WrongOrderNumber)?;
        bytes[NEXT..NEXT + 8].copy_from_slice(&after.to_le_bytes());
    }

    let mut metas: [core::mem::MaybeUninit<AccountMeta>; MAX_INNER] = [const { core::mem::MaybeUninit::uninit() }; MAX_INNER];
    let mut infos: [&AccountInfo; MAX_INNER] = [vault; MAX_INNER];
    for i in 0..n {
        metas[i].write(AccountMeta::new(inner[i].key(), flags[i] & WRITABLE != 0, flags[i] & SIGNER != 0));
        infos[i] = &inner[i];
    }
    // SAFETY: the first n entries were written just above.
    let metas = unsafe { core::slice::from_raw_parts(metas.as_ptr() as *const AccountMeta, n) };
    let bump_b = [bump];
    let seeds = [Seed::from(b"vault3"), Seed::from(&hash), Seed::from(&bump_b)];
    let signer = [Signer::from(&seeds)];
    slice_invoke_signed(&Instruction { program_id: target.key(), data: inner_data, accounts: metas }, &infos[..n], &signer)?;

    if let Some(guard) = guard {
        for floor in guards[1..].chunks_exact(9) {
            let token = inner.get(floor[0] as usize).ok_or(Fail::BadInstruction)?;
            let metas = [AccountMeta::readonly(token.key()), AccountMeta::readonly(vault.key())];
            slice_invoke(&Instruction { program_id: guard.key(), data: &floor[1..], accounts: &metas }, &[token, vault])?;
        }
    }

    if fee > 0 {
        let rent = Rent::get()?;
        if vault.lamports().saturating_sub(rent.minimum_balance(len)) < fee {
            return Err(Fail::NotEnoughFunds.into());
        }
        *vault.try_borrow_mut_lamports()? -= fee;
        *executor.try_borrow_mut_lamports()? += fee;
    }
    sol_log("bloxvault-v3 | order carried out");
    Ok(())
}

/// The instruction just before this one must be Solana's Ed25519 program checking exactly one signature, by the
/// owner wallet, over "BloxVault v3 order " + hex(sha256(order)), with signature, key and text all in its own data.
/// The Ed25519 program fails the whole transaction if that signature is wrong, so finding it here means it is good.
fn wallet_signed(sysvar_ix: &AccountInfo, owner: &[u8], order: &[u8]) -> ProgramResult {
    let ixs = Instructions::try_from(sysvar_ix).map_err(|_| Fail::NoWalletSignature)?;
    let current = ixs.load_current_index();
    if current == 0 {
        return Err(Fail::NoWalletSignature.into());
    }
    let ix = ixs.load_instruction_at(current as usize - 1).map_err(|_| Fail::NoWalletSignature)?;
    if ix.get_program_id() != &ED25519_PROGRAM {
        return Err(Fail::NoWalletSignature.into());
    }
    let d = ix.get_instruction_data();
    // [count u8, padding u8, then per signature: signature offset, signature ix, key offset, key ix,
    //  message offset, message size, message ix (u16 LE each)]
    if d.len() < 16 || d[0] != 1 {
        return Err(Fail::NoWalletSignature.into());
    }
    let at = |i: usize| u16::from_le_bytes([d[2 + 2 * i], d[3 + 2 * i]]);
    let (key_at, msg_at, msg_len) = (at(2) as usize, at(4) as usize, at(5) as usize);
    // u16::MAX: the signature, key and text are in this same Ed25519 instruction, not borrowed from another one.
    if at(1) != u16::MAX || at(3) != u16::MAX || at(6) != u16::MAX || msg_len != WALLET_MESSAGE_LEN {
        return Err(Fail::NoWalletSignature.into());
    }
    let key = d.get(key_at..key_at + 32).ok_or(Fail::NoWalletSignature)?;
    let msg = d.get(msg_at..msg_at + WALLET_MESSAGE_LEN).ok_or(Fail::NoWalletSignature)?;
    if key != owner {
        return Err(Fail::NoWalletSignature.into());
    }
    let mut hash = [0u8; 32];
    sha256(order, &mut hash);
    let mut want = [0u8; WALLET_MESSAGE_LEN];
    want[..19].copy_from_slice(WALLET_PREFIX);
    const HEX: &[u8; 16] = b"0123456789abcdef";
    for (i, b) in hash.iter().enumerate() {
        want[19 + 2 * i] = HEX[(b >> 4) as usize];
        want[20 + 2 * i] = HEX[(b & 15) as usize];
    }
    if msg != want {
        return Err(Fail::NoWalletSignature.into());
    }
    Ok(())
}

fn u64_at(b: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(b[at..at + 8].try_into().unwrap())
}

fn sha256(data: &[u8], out: &mut [u8]) {
    sha256_parts(&[data], out)
}
#[cfg(target_os = "solana")]
fn sha256_parts(parts: &[&[u8]], out: &mut [u8]) {
    unsafe { pinocchio::syscalls::sol_sha256(parts.as_ptr() as *const u8, parts.len() as u64, out.as_mut_ptr()) };
}
#[cfg(not(target_os = "solana"))]
fn sha256_parts(_: &[&[u8]], _: &mut [u8]) {
    unimplemented!("only on chain")
}
