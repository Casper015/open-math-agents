# Erdős 1052 supplier certificates

This cloud job checks the two 139-branch proofs sequentially on the existing pinned Formal Conjectures environment. It eliminates the monolithic `SupplierSplit.olean` emission that failed in attempt `9914a4bf`. Neither of the original supplier modules is an import.

## Run

The archive extracts to `chunks/`. From that directory, use either command on the cloud machine:

```sh
./run.sh split
./run.sh all
```

`split` builds 66 modules, reloads the first theorem and audits `OMA.case139_supplier_split`. `all` includes that checkpoint, the 487 split and a final audit of all four declarations, including `OMA.ThirdSupplier139.obstruction`. There are 196 modules in the complete graph. An initial `split` run is optional. `./run.sh --plan all` lists the order without invoking Lake or Lean.

The defaults are `FC_DIR=/data/lean1052/fc`, `ELAN_HOME=/data/lean1052/elan`, and an output directory `.build/` beside the script. The pinned Mathlib and upstream Erdős reduction objects must already be available to `lake env`. The runner needs Bash, Python 3 on Linux and the existing toolchain. It neither uses a shared staging directory nor writes proof objects into the FC checkout.

## Failure, metrics and restart

One `lean -j1` process runs at a time. `STAGE_TIMEOUT` defaults to 1800 seconds **per module**. This sets no time or memory guarantee for the complete job. `CHUNK_BUILD_DIR` can put the cache and logs on persistent storage.

* `.build/status.json` identifies the current module or the first failure. For a compiler failure it includes the exit code, signal where available, elapsed seconds, peak RSS in KiB and log path.
* `.build/logs/<module>.log` contains the compiler output. `.build/metrics.jsonl` appends a separate resource record for each attempted module.
* A failure stops the sequence. A compiler result is committed to the cache only after successful exit and a complete nonempty object. A missing or unexpected axiom report also fails the run. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
* Rerun the same command after fixing a failure. Cached objects and sidecars are hash-checked. The runner tracks source and dependency hashes, the compiler and the direct external objects. Changed source invalidates its dependents. Audit modules rerun. Use a new `CHUNK_BUILD_DIR` if the underlying pinned dependency installation is replaced independently.
* After the full audit passes, the final theorem is available by importing `SupplierChunks.Final` with `.build/lib` on `LEAN_PATH`.

## Module boundaries

The two branches share the chain estimates, Euler-product identity, smooth-number coverage argument, lookup-tree soundness, prime-row rule and supporting types. Numerical modules for values, product closure and cuts use lightweight imports. The upstream Erdős reduction enters the analytical and assembly stages.

| Stage | First split | 487 split |
|---|---:|---:|
| Independent multiplier-closure modules | 16 | 43 |
| Prime-row modules, at most 192 smooth values each | 5 | 18 |
| Witness-prime groups, at most five primes each | 6 | 15 |
| Individual terminal-cut certificates | 10 | 17 |

The final numerical facts about the nine forced primes are in `SupplierChunks.FinalNumbers`. The result and audit modules contain no `decide +kernel` computations of their own.

## Preparation checks

`python3 verify.py` checks all generated module hashes, dependency coverage, the lookup trees, smooth-number coverage, proper-factor rows, witness primes and all 27 strict inequalities using exact integer arithmetic. It also compares the four public theorem signatures if the two original sources are present one directory up. These are offline checks. The cloud compiler run supplies the Lean verdict.

For local source regeneration in the shared workspace, `generate.py` reads the existing `../SupplierSplit.lean` and `../Supplier487.lean`. Cloud execution uses the shipped `src/` directly.
