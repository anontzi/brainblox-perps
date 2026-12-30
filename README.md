# Brainblox Perps

Percolator perps through vault v3, our two-signature vault. Experiment.

Not audited, not deployed, local only.

The vault needs two signatures for every order, the owner wallet's (Ed25519) and an ML-DSA-44 key's. In v3 an order
names one exact instruction of another program (program, accounts, flags, data) and the vault carries it out.
Percolator perps is the first target. In a local test the vault opened an account, deposited, traded and withdrew
on Percolator core (commit a6c7e9d, compiled file matching its programs.json).

### Balance floors, written in Lean

Both signatures can also lock a floor: "after this instruction, this token account of the vault still holds at least
X". The check is a small program written in Lean ([`lean/Guard.lean`](lean/Guard.lean)). The vault calls it after
the instruction, and if the balance is under the floor, or the account got a new owner, delegate or close authority,
the whole transaction fails. Up to two floors per order. The vault that calls it is still written in Rust.

    // the deposit may not leave the vault with less than 400 USDC
    { ...deposit, guard: { program: GUARD, floors: [{ account: vaultUsdc, atLeast: 400_000_000n }] } }

Floors are optional: an order without one behaves as before. A floor is not a margin or liquidation rule inside
Percolator.

- `./lean/build.sh`, `npm run build`, then `npm test`
- `tests/gate.test.mjs` the gate, with a token transfer as the instruction
- `tests/lean-guard.test.mjs` the Lean balance guard on its own
- `tests/percolator.test.mjs` the vault trading on Percolator, with floors on deposit and withdrawal (skipped until
  `tests/percolator/percolator.so` and `lean/build/guard.so` are there, see below)

Not done yet: closing a vault, the chat and game side, devnet.

## Vault in Lean

[`lean/`](lean/) is a second vault, written in Lean and compiled with
[lean-svm](https://github.com/aeyakovenko/lean-svm), with ML-DSA-44 verification in Lean too. It sends SOL only; it
cannot call Percolator or any other program yet.

## Percolator

Perps run on [Percolator](https://github.com/aeyakovenko/percolator-lean) by Anatoly Yakovenko (Apache-2.0).
Tested against commit a6c7e9d. We did not write or audit Percolator.

To run the perps tests, build Percolator's core program from upstream and copy it in:

    git clone https://github.com/aeyakovenko/percolator-lean && cd percolator-lean && git checkout a6c7e9d
    lake build lean-svm:lean-svm Percolator.Core.Program
    mkdir -p build
    LEAN_PATH=.lake/packages/lean-svm/.lake/build/lib/lean:.lake/build/lib/lean \
      .lake/packages/lean-svm/.lake/build/bin/lean-svm build Percolator.Core.Program Percolator.Core.program \
      -o build/percolator.so --certify

Check its sha256 against `programs.json`, then put it in `tests/percolator/percolator.so`.
