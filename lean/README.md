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

## Run it

    ./lean/build.sh   # fetches lean-svm, checks the theorem, builds both programs into lean/build/
    npm install
    node --test tests/lean-*.test.mjs

A withdrawal costs about 445,000 compute units and needs a v1 transaction (the signature is 2,420 bytes).

## What is proved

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
