# Formal checks for version 2.0

The 18 local modules use Lean 4.19.0 and the mathlib revision pinned in [lakefile.toml](lakefile.toml). [verification.txt](verification.txt) lists hashes and the axiom audit for 68 theorems. The verifier treats warnings as errors and permits only propext, Classical.choice and Quot.sound. Some results depend on fewer axioms.

## Scope of formal verification

| Part of the paper | Formal result |
| --- | --- |
| §8.1, one active letter | [CarrierStep](CarrierStep.lean) and [CarrierBack](CarrierBack.lean) prove both inverse identities, preservation of the half-open unit interval, the decision for output B and the formula for the dyadic threshold. |
| §§8.1, 8.3, 9, changes of density | [CarrierCost](CarrierCost.lean) gives the two quadratic bounds and log errors. [CarrierDensity](CarrierDensity.lean) bounds the mass of an event in a finite partition from an entropy hypothesis. |
| §8.2, description budget | [CarrierKraft](CarrierKraft.lean) bounds discarded trials with disjoint time intervals and reissued weights for a finite enumeration with the stated reservation and fresh-cost hypotheses. |
| §8.4, prediction | [CarrierPredict](CarrierPredict.lean) proves the adaptive survival and exponential estimates for a finite experiment with arbitrary mixtures and fresh Bernoulli tests, including the final numerical inequality. |
| §8.5, slopes and cells | [CarrierSlope](CarrierSlope.lean) controls an active log factor, finite products and the discrepancy of partial sums. [CarrierPack](CarrierPack.lean) proves the H+2 packing bound for disjoint intervals of the prescribed minimum length meeting a cell. |
| §8.5, letters at a cut | [CarrierGuard](CarrierGuard.lean) proves the two forward choices with the settled part fixed and the reverse bound of one plus the pending count. [CarrierSchedule](CarrierSchedule.lean) derives the reverse bound from nested lifetimes and known tests off the pending set. |
| §10, distinguishing prefixes | [MarkSignal](MarkSignal.lean) combines the finite failure count with probability bounds under the stated independence and rarity hypotheses. [MarkBlock](MarkBlock.lean) and [MarkList](MarkList.lean) check Liu's finite permutation, its inverse and the three- and five-choice lists for partial words. |
| §10.1, full joins and meets | [MarkLattice](MarkLattice.lean) derives the universal properties from bounded composition, one-sided comparisons and a pointwise choice of one of two prefixes. [MarkPrime](MarkPrime.lean) proves the prime ideal separation used for distributive lattices. |
| §11, finite differences | [MarkIdeals](MarkIdeals.lean) forces each maximal avoiding ideal to occur as a coordinate. [MarkRepresent](MarkRepresent.lean) and [MarkFibre](MarkFibre.lean) prove the set-valued criterion for the congruence induced by a join homomorphism. The construction uses a coordinate for every required ideal and repeated copies of the quotient tests. |

The infinite priority schedules, the probability laws and limiting arguments, the complexity machines and randomness results, and the computable presentation in §11 are arguments in the paper. The files do not formalize the full theorems about infinite sequences. The original indicator construction is covered by the paper and its separate finite test program.

## Reproduction

Run from this directory with the pinned toolchain and Python 3.10 or later. Fetch the dependency and its compiled objects and then run the verifier.

```sh
lake update
lake exe cache get
lake env python verify.py --jobs 2
```


A prebuilt pinned mathlib tree also works. Set `LEAN_PATH` to its compiled library and those of its dependencies, and pass `python verify.py --lean /path/to/lean`. The verifier excludes local build products, compiles the local dependency graph into a fresh temporary directory and checks each printed axiom list before writing the report. To keep the supplied report intact, pass `--report fresh.txt`.
