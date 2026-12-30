# Vault in Lean

A SOL vault that needs two signatures for every withdrawal: the owner wallet signs the transaction, and an
ML-DSA-44 key signs the exact withdrawal (network, vault, nonce, expiry, destination, amount). The vault and the
ML-DSA-44 verification are both written in Lean and compiled to sBPF with
[lean-svm](https://github.com/aeyakovenko/lean-svm) by Anatoly Yakovenko (Apache-2.0, rev 8393f43).

Early work. Not audited, not deployed, tested in LiteSVM only.

| File | What it is |
| --- | --- |
| `MlDsa.lean` | ML-DSA-44 verification (FIPS 204, Algorithm 8), SHAKE and NTT included |
| `LeanVault.lean` | the vault: `init`, 22 `prepare` steps that build the key on chain, `withdraw` |
| `LeanVaultProof.lean` | the theorem below |
| `Guard.lean`, `GuardProof.lean` | the balance guard for the v3 vault and its theorem |

## Balance guard

`Guard.lean` is a separate program the v3 vault (`../program`) calls after an instruction: the token account must
belong to the vault, have no delegate or close authority, and hold at least the signed floor. It only reads.

`floor_holds` (in `GuardProof.lean`): if the guard succeeds, the balance it read is at least the floor in its data,
the account's token owner is the second account, and it had no delegate and no close authority. Same three axioms,
no `sorry`.

Not proved: that the vault calls the guard (that part is Rust, covered by tests only), and, as below, that the
compiled bytes behave like the Lean program. The read-bounds check reports `NOT CERTIFIED` for the guard too.

## Run it

    ./lean/build.sh   # fetches lean-svm, checks the theorems, builds the programs into lean/build/
    npm install
    node --test tests/lean-*.test.mjs

A withdrawal costs about 445,000 compute units and needs a v1 transaction (the signature is 2,420 bytes).

## What is proved about the SOL vault

`withdraw_needs_both`: if `withdraw` succeeds, the second account signed the transaction and is the owner stored
in the vault, and ML-DSA verification returned success. It depends on `propext`, `Classical.choice` and
`Quot.sound`, with no `sorry`.

## What is not proved

- Nothing yet about `init` and `prepare` leaving the funds alone.
- The theorem does not state that both checks happen before the lamports move.
- It is about the Lean program. There is no kernel proof yet that the compiled bytes behave like it; `--certify`
  runs lean-svm's compiler checks, and its read-bounds check reports `NOT CERTIFIED` for both programs.
- That the verifier matches FIPS 204 is tested against `@noble/post-quantum`, not proved, and not yet run against
  the NIST test vectors.

Also: the program must be deployed with its upgrade authority removed for any of this to bind.
