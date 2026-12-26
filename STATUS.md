# Review status

[Conjecture IV.1](https://arxiv.org/pdf/1508.02820v3#page=4) concerns the unique trace minimizer. Generic vector identifiability in the stated full-frequency setting is known from Theorem III.1. Earlier [numerical tests](https://arxiv.org/pdf/1209.2076#page=5) and the [residue scaling](https://arxiv.org/pdf/1808.07414#page=6) are prior work.

The [paper](paper.pdf) proves nonunique optima for unit taps and strict failure for taps 1 and 2 on open sets at length 21. For the dimensions and supports in Section 4, strict failure tends to probability one along a family of positive windows for each fixed law giving nonvanishing signals full mass. Section 6 also proves a vanishing optimal trace fraction in probability for a growing sequence of sizes and exchangeable nonvanishing entries, with a possibly law-dependent choice of windows.

These results rule out almost-everywhere and dense-open interpretations of “most” for the indicated windows, and a positive success fraction uniform in windows at the family sizes. They do not estimate success for a prescribed well-conditioned window or for a distribution of windows, and do not contradict the high success rates reported in the experiments of the conjecture's authors.

Independent AI reviews rederived the original constructions and limiting arguments. The real and optimal-value additions are AI-assisted. An independent AI reader compared the added Lean statements with the text. The Lean files were also written with heavy use of AI systems. Both public programs passed their exact tests. The separate integer certificate in Section 3 was also checked by leading minors and direct lag sums. The finite tests alone establish no asymptotic claim. No human expert or journal has reviewed this work.

## Proved in Lean

Lean 4.19.0, no further library, `cd lean && sh build.sh`. Axioms used: at most `propext`, `Classical.choice`, `Quot.sound`. The general algebraic results use an ordered field with a number of modulus one in place of exp(−2πi/N). The tie statements and one direction of the Fourier link need a primitive N-th root of unity.

* Section 1: the link between Fourier intensities and windowed lag sums, in both directions.
* Section 2: the gap 30603/200000 on a ball of radius 10⁻⁶ around the sparse vector, the tie for unit taps, the filled example.
* Section 3: energy 645, trace 627, positive definiteness, same data, the ball of radius 1/500 with saving 18, the tie for unit taps.
* Section 4: the family theorem for all admissible sizes and supports and all nonvanishing signals.
* Section 5: joint perturbations of signal and window, complex windows included.
* Section 6: failure probability tending to one at fixed size, the bound on the trace fraction, and its limit for growing dimensions. The last two assume that the field is Archimedean.

In the general Section 6 statements the event is that some positive definite feasible matrix has trace below the stated bound. A law is a probability measure on a σ-algebra containing the open sets.

### Real optimal value

The verification discussion in the paper predates these additions. [Real.lean](lean/STliFT/Real.lean) proves the Archimedean hypothesis for the bundled Cauchy reals and fixes the two omitted ruler positions at m+2 and m+3 for every m ≥ 3. The window parameter may depend on the laws.

[Infimum.lean](lean/STliFT/Infimum.lean) constructs an infimum by approximating the lower cut with a Cauchy sequence. [Value.lean](lean/STliFT/Value.lean) proves nonnegativity of all feasible traces and defines the real optimal value. For any threshold c, `value_lt` equates a strict bound by c with existence of a feasible trace strictly below c. The value equals the trace of any minimizer.

* `family_limsup` proves the Section 4 bound as a greatest lower bound of eventual upper bounds for positive t near zero.
* `value_collapse` gives an event of probability greater than 1−κ on which 0 ≤ value < η times energy, for every η, κ > 0 at sufficiently large m. This uses the open event supplied by the positive definite witnesses. It assumes exchangeable laws with nonvanishing signals almost surely.

## Not proved in Lean

* Attainment of the minimum in general and measurability of the optimal value function.
* That exp(−2πi/N) is a primitive root of unity, and that Borel probability measures are laws in the sense used.
* The expected energy share in Section 6.
* That independent identically distributed entries are exchangeable, and that balls have positive Lebesgue measure.
* The remark on rank-one approximations, and the numerical example at length 29, which only [check.py](check.py) tests.
