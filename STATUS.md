# Review status

[Conjecture IV.1](https://arxiv.org/pdf/1508.02820v3#page=4) concerns the unique trace minimizer. Generic vector identifiability in the stated full-frequency setting is known from Theorem III.1. Earlier [numerical tests](https://arxiv.org/pdf/1209.2076#page=5) and the [residue scaling](https://arxiv.org/pdf/1808.07414#page=6) are prior work.

The [paper](paper.pdf) proves nonunique optima for unit taps and strict failure for taps 1 and 2 on open sets at length 21. For the dimensions and supports in Section 4, strict failure tends to probability one along a family of positive windows for each fixed law giving nonvanishing signals full mass. Section 6 also proves a vanishing optimal trace fraction in probability for a growing sequence of sizes and exchangeable nonvanishing entries, with a possibly law-dependent choice of windows.

These results rule out almost-everywhere and dense-open interpretations of “most” for the indicated windows, and a positive success fraction uniform in windows at the family sizes. They do not estimate success for a prescribed well-conditioned window or for a distribution of windows, and do not contradict the high success rates reported in the experiments of the conjecture's authors.

Independent AI reviews rederived the constructions and limiting arguments. The Lean files were also written with heavy use of AI systems. Both public programs passed their exact tests. The separate integer certificate in Section 3 was also checked by leading minors and direct lag sums. The finite tests alone establish no asymptotic claim. No human expert or journal has reviewed this work.

## Proved in Lean

Lean 4.19.0, no further library, `cd lean && sh build.sh`. Axioms used: at most `propext`, `Classical.choice`, `Quot.sound`. All statements are over an arbitrary ordered field with a number of modulus one in place of exp(−2πi/N). The tie statements and one direction of the Fourier link need a primitive N-th root of unity.

* Section 1: the link between Fourier intensities and windowed lag sums, in both directions.
* Section 2: the gap 30603/200000 on a ball of radius 10⁻⁶ around the sparse vector, the tie for unit taps, the filled example.
* Section 3: energy 645, trace 627, positive definiteness, same data, the ball of radius 1/500 with saving 18, the tie for unit taps.
* Section 4: the family theorem for all admissible sizes and supports and all nonvanishing signals.
* Section 5: joint perturbations of signal and window, complex windows included.
* Section 6: failure probability tending to one at fixed size, the bound on the trace fraction, and its limit for growing dimensions. The last two assume that the field is Archimedean.

In Section 6 the event is that some positive definite feasible matrix has trace below the stated bound. A law is a probability measure on a σ-algebra containing the open sets.

## Not proved in Lean

* Existence of the minimum trace, and measurability of the sets defined through it.
* That the real numbers are an Archimedean ordered field and exp(−2πi/N) a primitive root of unity, and that Borel probability measures are laws in the sense used.
* The lim sup form in Section 4 and the expected energy share in Section 6.
* That independent identically distributed entries are exchangeable, and that balls have positive Lebesgue measure.
* The remark on rank-one approximations, and the numerical example at length 29, which only [check.py](check.py) tests.
