# Nonuniqueness and strict trace gaps for STliFT at half overlap

[Jaganathan, Eldar and Hassibi, Conjecture IV.1](https://arxiv.org/pdf/1508.02820v3#page=4) conjecture that the true outer product uniquely minimizes the noiseless trace program for “most” nonvanishing signals. They do not define “most”. They assume nonzero window taps, 2L ≤ W ≤ N/2 and 4L ≤ M ≤ N. Their Theorem III.1 gives generic identification among vectors up to phase in our full-frequency setting. [Sun and Smith, Table 1](https://arxiv.org/pdf/1209.2076#page=5) had already reported numerical failures at large hops.

**The true outer product can have strictly larger trace than a positive definite matrix matching every measured intensity.** This happens on a nonempty open set of complex signals for one fixed window with taps 1 and 2. A unit window gives a separate open set with distinct minimizers. Both examples use length 21, hop 5, width 10, all 21 frequencies and six zero-padded frames. Nonvanishing means every sample is nonzero.

This refutes the readings “almost every signal” and “a dense set of signals” of the conjecture. **It does not contradict success with high probability for ordinary windows**, which the conjecture's authors report in experiments with a constant window. Failure with probability near one is proved only for a family of windows with extreme tap ratios. See [Limits](#limits).

The Lean 4 proofs of the constructions, open sets and family theorem work over ordered fields. The growing-dimension trace results require an Archimedean ordered field. The real-number construction and this extra property are proved in Lean. [What is and is not proved in Lean](#lean) is listed below.

[Read the paper](paper.pdf) · [TeX source](paper.tex) · [Lean statements](lean/STliFT/Main.lean) · [Review status](STATUS.md)

The paper's abstract and Section 7 describe the Lean development before the real-number and optimal-value additions. The list below is current.

## What the examples rule out

* For the two-weight window, Section 3 gives a signal with energy 645 and a feasible matrix of trace 627. Every sample magnitude of the signal lies between 1 and 12. The same saving holds throughout a complex Euclidean ball of radius 1/500. For unit taps a corresponding ball gives a tie. Success can therefore be neither almost everywhere nor dense for these windows.
* Sections 4–6 take W = 2L and N = TL + 1 with T ≥ 4. A subset of positions 1 through L must realize every distance from 0 through L−1 and omit at least three positions. This works at L = 7, including N = 29. For each such choice the paper gives positive windows w(t), 0 < t < 1. Each fixed nonvanishing signal eventually admits a strictly better positive definite competitor as t decreases to zero. The threshold can depend on the signal. Strict failure here persists under small joint perturbations of signal and window.
* For **any fixed law** giving nonvanishing signals probability one, strict failure probability tends to one along that same family. Hence there is no positive lower bound on success probability uniform over allowed windows at those sizes. With fixed T, L = m² + 1 and exchangeable nonvanishing entries, one can choose a deterministic, possibly law-dependent sequence of windows making optimal trace divided by signal energy tend to zero in probability. This includes iid entries with no atom at zero.

The construction uses the known [fixed-trace criterion](https://arxiv.org/pdf/1206.0102#page=10), [reciprocal residue scaling](https://arxiv.org/pdf/1808.07414#page=6) and [restricted difference bases](https://users.renyi.hu/~p_erdos/1948-09.pdf#page=2). The step specific to this problem is to control trace and positive definiteness while fitting all overlapping frames of the same window, including the boundaries.

## Reproduce

Run both checks in one command with Python 3.9 or later and its standard library.

```sh
python3 check.py && python3 independent.py
```

| Example | Window | True trace minus the specified competitor's trace |
|---|---|---|
| Section 2, filled signal | Unit | 0, distinct optima |
| Section 2, scaled | Two weights | 30603/200000 |
| Section 3, energy 741 | Unit | 0, distinct optima |
| Section 3, energy 645 | Two weights | 18 |
| Section 4, length 29, all ones, t = 1/1000 | Several scales | Strictly between 3.9 and 4 |

[check.py](check.py) tests every weighted lag and positive leading minors over the rationals. [independent.py](independent.py) uses a different integer matrix, polynomial interpolation for data equality, and Newton identities for a positive definiteness margin. These programs verify finite witnesses. The paper proves the open-set and limit statements. A positive saving is a lower bound on how much trace the optimum saves.

## Lean

Run the following command with Lean 4.19.0. All sources are included.

```sh
cd lean && sh build.sh
```

The script compiles all files, refuses the words for unproved or trusted steps, and prints the axioms of each final statement. They are at most `propext`, `Classical.choice` and `Quot.sound`. The definitions are in [Defs.lean](lean/STliFT/Defs.lean). See [Main.lean](lean/STliFT/Main.lean), [Real.lean](lean/STliFT/Real.lean) and [Value.lean](lean/STliFT/Value.lean) for the statements.

The algebraic statements use an ordered field `K` and its complex numbers. The strict-gap and family results use `ζ` of modulus one in place of exp(−2πi/N). The ties and one direction of the Fourier equivalence require a primitive root. The fixed-size probability result takes a positive sequence tending to zero. The two general trace-fraction results take `Archimedean K`. The bundled Cauchy reals supply an instance with a proof of this property.

For the real field, `value` is the infimum of all feasible traces. Lean proves it equals the trace of any minimizer. Section 4's upper limit is the greatest lower bound of the eventual upper bounds as t decreases to zero. For every η, κ > 0 the growing-dimension theorem gives, at every sufficiently large size, a measurable event of probability greater than 1−κ on which the infimum is nonnegative and strictly below η times the signal energy. The law is still supplied as a hypothesis.

| Paper | Lean |
|---|---|
| Section 1, intensities at all N frequencies and windowed lag sums determine each other | `lifted_iff_autocorr` |
| Section 2, gap 30603/200000 on a ball, tie for unit taps, filled example | `sparse_gap`, `sparse_tie`, `filled_example` |
| Section 3, energy 645, trace 627, positive definite, same data | `trace_gap` |
| Section 3, ball of radius 1/500 with saving 18 | `trace_gap_ball`, `lift_not_minimal` |
| Section 3, unit taps, two minimizers | `two_minimizers` |
| Section 4, all admissible sizes and all nonvanishing signals | `family`, `family_limsup` |
| Section 5, signal and window perturbed together | `family_near` |
| Section 6, fixed size | `failure_probability` |
| Section 6, growing dimensions | `trace_fraction_at`, `trace_fraction`, `real_trace_fraction`, `value_collapse` |

Not proved in Lean:

* General attainment of the infimum and measurability of the optimal value itself.
* That exp(−2πi/N) is a primitive root of unity. A Borel probability measure on ℂᴺ is a law in the sense of [Law.lean](lean/STliFT/Law.lean).
* The expected energy share in Section 6. Lean proves the tail bound directly.
* Independent identically distributed entries are exchangeable. Balls have positive Lebesgue measure.
* The remark on rank-one approximations and the numerical example at length 29.

## Limits

“Most” has no numerical threshold in the conjecture. The open sets rule out almost-everywhere and dense-open guarantees. They give no typical failure rate for a chosen window, and for a fixed window the failure sets found here can be small. The family in Section 4 has tap ratio t⁻²⁰. We make no claim about averaging over windows or about noisy data. The conjecture's authors report success with very high probability for Gaussian signals of length 32 with a constant window when 2L ≤ W ≤ N/2. Our results neither reproduce nor contradict this. Failure concerns the trace relaxation. Other recovery methods and identifiability of particular vectors are separate questions.

## Authorship and review

The author is dIHlHIb. The proofs, the Lean files, the programs and the text were produced with heavy use of AI systems. Independent AI reviews rederived the original proofs. The real-field and optimal-value extensions are AI-assisted. An independent AI reader compared the added Lean statements with the text. No human expert or journal has reviewed the work.

[MIT code and CC BY 4.0 text](LICENSE) · [Citation](CITATION.cff)
