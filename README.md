# The dissipation cost of approximating a reversible binary movie

Lean formalization of the headline result (Theorem 1, especially equations (4)–(5), and its Appendix A observables) in [Mark Gladden's manuscript](https://hexagonmath.org/2612.03983v1). For the prescribed ideal binary movie, at all sufficiently small positive TV tolerances ε, the optimal stationary entropy production, jump rate, and peak escape rate over **all** admissible finite hidden models have orders 1/ε, 1/ε, and 1/ε². **One and the same** irreducible upper model meets all three bounds and satisfies the stated observable constraints. Its short-window movie *approximates* the telegraph law; exact equality of the short-window movie belongs to the ideal law.

## Where to look

* [Palomar/Challenge.lean](Palomar/Challenge.lean): the independent, fixed, 496-line mathematical statement using only ten direct Mathlib imports. The target is `C195Palomar.frozenRateWithExactObservables : C195Palomar.Obs.FullClaim`. Its single `sorry` is intentional **only on the judge's Challenge side**.
* [Palomar/Solution.lean](Palomar/Solution.lean): the proved version of that target. The comparator also checks the independent definition `C195Palomar.Obs.FullClaim`; the accepted Solution uses only `propext`, `Classical.choice` and `Quot.sound`.
* [FIELD-COVERAGE.md](FIELD-COVERAGE.md): how the fixed target and native source supply each manuscript conclusion, including the finite tape tied to the same model's actual crossing observations on every measurable rectangle.
* [LeanPool/BinaryMovieApproximation/WitnessExact.lean](LeanPool/BinaryMovieApproximation/WitnessExact.lean): original full native result, with no change to its statement or source. Twelve top-level `C195Canonical*.lean` files supply the independent language and its bridges.
* [formalization.yaml](formalization.yaml) and [comparator.json](comparator.json): project metadata and mechanical target selection. The two plain-text build-order files identify the included native and bridge modules.

## Checking the project

Use [the pinned toolchain](lean-toolchain), Lean 4.36.0, and keep [the committed dependency revisions](lake-manifest.json). With the dependencies available in Lake's normal package/cache locations:

```sh
lake build PalomarSolution
lake build PalomarChallenge
lake comparator --config comparator.json
```

That last invocation is the ordinary local comparison. For venue-equivalent protection, the Challenge must be compiled under a protected alias from clean canonical dependency sources alone, exported separately, then compared against the built Solution export. The private verification used the protected configuration and `lake comparator --config <protected-config> --challenge-from-export <challenge.ndjson> --solution-from-export <solution.ndjson>`, followed by independent `con-ron --jobs=1 --verified <solution.ndjson>` and advisory NanoDa. The large reproducible NDJSON files, dependency checkouts, compiler caches and local logs are deliberately not part of the source package.

## Verification status

All 495 native source modules were freshly rebuilt serially; the full native theorem and its standard axiom list matched the frozen source. The native export passed unmodified stock Lean in 47.54 s. The **distinct, protected** local Palomar-style comparison of the independent Challenge and this complete Solution passed the unmodified comparator (including its stock Lean kernel) in 59.23 s. Mandatory independent con-ron accepted all 59,869 declarations of the same protected Solution in 13.26 s; advisory NanoDa also passed. All 4,927 canonical dependency modules were audited, with no project source in the Challenge's imports. The separate, offline release rehearsal loaded this Lake project and re-elaborated both checked-in entry points using the freshly built native/bridge artifacts. This is not a claim about hosted CI or editorial acceptance. No public registry submission or change to a Lean Pool snapshot was made. See the companion private verification archive for commands, digests, resource receipts, and exact scope.
