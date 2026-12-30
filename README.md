# Brainblox Perps

Percolator perps through vault v3, our two-signature vault. Experiment.

Not audited, not deployed, local only.

The vault needs two signatures for every order, the owner wallet's (Ed25519) and an ML-DSA-44 key's. In v3 an order
names one exact instruction of another program (program, accounts, flags, data) and the vault carries it out.
Percolator perps is the first target. In a local test the vault opened an account, deposited, traded and withdrew
on Percolator core (commit a6c7e9d, compiled file matching its programs.json).

- `npm run build`, then `npm test`
- `tests/gate.test.mjs` the gate, with a token transfer as the instruction
- `tests/percolator.test.mjs` the vault trading on Percolator (skipped until `tests/percolator/percolator.so` is there)
- `pod/` compiling Percolator and running its proof

Not done yet: closing a vault, the chat and game side, devnet.

## Percolator

Perps run on [Percolator](https://github.com/aeyakovenko/percolator-lean) by Anatoly Yakovenko (Apache-2.0).
Tested against commit a6c7e9d. We did not write or audit Percolator.
