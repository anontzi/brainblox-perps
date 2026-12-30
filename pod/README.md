# pod

`run.sh` compiles Percolator's core program on a big Linux machine, checks the file against the hash in upstream's
`programs.json`, then starts upstream's kernel proof that the compiled file does what the Lean program does.

- We ran the compile part. The result matched upstream's hash.
- We have **not** finished the proof run: we stopped it after 26 minutes, so there is no result, pass or fail.
- The proof is about upstream's program only. It does not show Percolator is free of bugs, and it says nothing about
  the v3 gate in `program/`.

Put the compiled file in `tests/percolator/percolator.so`, then `npm test`. Without it the perps tests are skipped.
