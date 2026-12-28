# Checking STliFT

Author dIHlHIb. AI-generated work without human review.

Run `sh build.sh` here with Lean 4.19.0 on PATH. The script uses one process at a time and prints axiom queries for the original and added results. All dependencies are included. The RelRoots arithmetic modules, including a powers and list excerpt, are from the same author's MIT-licensed reliability-roots-high-connectivity package.

Read STliFT/Defs.lean for the field and matrix model, Main.lean for the general theorems and Audit.lean for their dependency checks. Growth.lean and Limit.lean assume an Archimedean field in the two trace-fraction results. Real.lean proves that property for the Cauchy reals. Infimum.lean and Value.lean address Section 4's upper limit and Section 6's bound on the optimal value. [STATUS.md](../STATUS.md) specifies what the law hypotheses and infimum formulation cover.
