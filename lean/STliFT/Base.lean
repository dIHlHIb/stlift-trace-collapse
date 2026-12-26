import STliFT.Positive
/-!
# The starting matrix of Section 4

`kept` is the set `J` and `fixed` the set `F ⊆ J` of the paper. The matrix `Y₀` constructed here is
positive definite with a margin, its trace is close to `Σ_J |x i|²`, and it agrees with `x x*` on
`J × J` except for the pairs of distinct indices in `F` and the diagonal on `J \ F`.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- `x` restricted to a set. -/
def restrict (p : Nat → Bool) (x : Nat → Cx K) : Nat → Cx K := fun i => if p i then x i else 0

/-- `Σ_{i ∈ J} |x i|²`. -/
def partEnergy (N : Nat) (p : Nat → Bool) (x : Nat → Cx K) : K :=
  sum N fun i => if p i then normSq (x i) else 0

theorem energy_restrict (N : Nat) (p : Nat → Bool) (x : Nat → Cx K) :
    energy N (restrict p x) = partEnergy N p x := by
  unfold energy partEnergy restrict; apply sum_congr; intro i _
  split
  · rfl
  · exact normSq_zero

theorem partEnergy_le (N : Nat) (p : Nat → Bool) (x : Nat → Cx K) : partEnergy N p x ≤ energy N x :=
  sum_le_sum fun i _ => by
    split
    · exact le_refl _
    · exact normSq_nonneg _

theorem partEnergy_lt {N : Nat} {p : Nat → Bool} {x : Nat → Cx K} {i : Nat} (hi : i < N) (hp : p i = false)
    (hx : x i ≠ 0) : partEnergy N p x < energy N x := by
  have h : 0 < sum N fun i => normSq (x i) + -(if p i then normSq (x i) else 0) := by
    refine sum_pos (a := i) (fun j _ => ?_) hi ?_
    · dsimp only; split
      · right; cring
      · rw [neg_zero, add_zero]; exact normSq_nonneg _
    · dsimp only; rw [hp, if_neg (by decide), neg_zero, add_zero]; exact normSq_pos hx
  rw [sum_add, sum_neg] at h
  exact pos_comb h rfl

theorem exists_small {ε M : K} (hε : 0 < ε) (hM : 0 ≤ M) :
    ∃ θ : K, 0 < θ ∧ θ ≤ 1 ∧ ((2 : Int) : K) * θ ≤ 1 ∧ θ * M < ε := by
  have h2 : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
  have hd : 0 < ((2 : Int) : K) * (ε + M) := mul_pos _ _ h2 (add_pos_of_pos_of_nonneg hε hM)
  have hi := inv_pos hd
  have e := mul_inv _ (ne_of_gt hd)
  generalize (((2 : Int) : K) * (ε + M))⁻¹ = a at *
  have hθ := mul_pos _ _ hε hi
  have hb : ((2 : Int) : K) * (ε * a) ≤ 1 :=
    nonneg_comb (mul_nonneg (le_of_lt h2) (mul_nonneg hM (le_of_lt hi))) (by
      rw [← e]; cring)
  refine ⟨ε * a, hθ, ?_, hb, ?_⟩
  · refine le_trans (nonneg_comb (le_of_lt hθ) ?_) hb
    have : ((2 : Int) : K) = 1 + 1 := by cring
    rw [this]; cring
  · refine pos_comb (p := ε * (a * (((2 : Int) : K) * ε + M))) (mul_pos _ _ hε (mul_pos _ _ hi (add_pos_of_pos_of_nonneg (mul_pos _ _ h2 hε) hM))) ?_
    exact comb_mul (-ε) e (by cring)

/-- `|s + h|² - |s|² + Σ |u|² ≥ ½ Σ |u|² - 2 n |h|²` for `s = Σ u`, here multiplied by 2. -/
theorem spread (n : Nat) (u : Nat → Cx K) (h : Cx K) :
    sum n (fun i => normSq (u i)) ≤
      ((2 : Int) : K) * (normSq (sum n u + h) + -normSq (sum n u) + sum n fun i => normSq (u i)) +
        ((4 : Int) : K) * natCast n * normSq h := by
  have key : (sum n fun i => normSq (u i + ofReal ((2 : Int) : K) * h)) =
      sum n (fun i => normSq (u i)) + ((4 : Int) : K) * (sum n u * conj h).re + ((4 : Int) : K) * natCast n * normSq h := by
    induction n with
    | zero => rw [sum_zero, sum_zero, sum_zero, natCast, zero_mul, zero_re]; cring
    | succ n ih =>
      rw [sum_succ, ih, sum_succ, sum_succ, natCast]
      unfold normSq
      simp only [add_re, add_im, mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]; cring
  have h0 : 0 ≤ sum n fun i => normSq (u i + ofReal ((2 : Int) : K) * h) := sum_nonneg fun _ _ => normSq_nonneg _
  rw [key] at h0
  refine nonneg_comb (add_nonneg h0 (mul_nonneg (cast_nonneg (z := 2) (by decide)) (normSq_nonneg h))) ?_
  generalize sum n (fun i => normSq (u i)) = a
  unfold normSq
  simp only [add_re, add_im, mul_re, mul_im, conj_re, conj_im]; cring

theorem exists_lower {N : Nat} {x : Nat → Cx K} (hx : Nonvanishing N x) :
    ∃ m : K, 0 < m ∧ m ≤ 1 ∧ ∀ i, i < N → m ≤ normSq (x i) := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, le_refl _, fun i hi => by omega⟩
  | succ N ih =>
    obtain ⟨m, h1, h2, h3⟩ := ih fun i hi => hx i (by omega)
    obtain ⟨c, c1, c2, c3⟩ := exists_min h1 (normSq_pos (hx N (by omega)))
    refine ⟨c, c1, le_trans c2 h2, fun i hi => ?_⟩
    by_cases h : i = N
    · subst h; exact c3
    · exact le_trans c2 (h3 i (by omega))

theorem exists_base {N : Nat} {kept fixed : Nat → Bool} (hF : ∀ i, fixed i = true → kept i = true)
    {x : Nat → Cx K} (hx : Nonvanishing N x) {ε : K} (hε : 0 < ε) :
    ∃ (Y : Nat → Nat → Cx K) (μ : K), Hermitian N Y ∧ 0 < μ ∧ (∀ v, μ * energy N v ≤ form N Y v) ∧
      trace N Y < partEnergy N kept x + ε ∧
      (∀ i, fixed i = true → Y i i = outer x i i) ∧
      (∀ i j, i ≠ j → kept i = true → kept j = true → (fixed i = false ∨ fixed j = false) → Y i j = outer x i j) := by
  obtain ⟨m, m0, m1, hm⟩ := exists_lower hx
  let c : K := ((4 : Int) : K) * natCast N * energy N x + 1
  have hc0 : 0 ≤ ((4 : Int) : K) * natCast N := mul_nonneg (cast_nonneg (by decide)) (natCast_nonneg N)
  have hc : 1 ≤ c := nonneg_comb (mul_nonneg hc0 (energy_nonneg N x)) (by simp only [c]; cring)
  have hcp : 0 < c := lt_of_lt_of_le zero_lt_one hc
  obtain ⟨θ, t0, t1, t2, t3⟩ := exists_small hε (M := natCast N * c) (mul_nonneg (natCast_nonneg N) (le_of_lt hcp))
  let D : Nat → K := fun i => if fixed i then θ * normSq (x i) else if kept i then θ * c else θ
  let ξ := restrict kept x
  let φ := restrict fixed x
  let Y : Nat → Nat → Cx K := fun i j => outer ξ i j + (diag D i j + -(ofReal θ * outer φ i j))
  have hYh : Hermitian N Y := by
    refine (outer_hermitian N ξ).add ((diag_hermitian N D).add (Hermitian.neg ?_))
    intro i j hi hj
    rw [conj_mul, conj_ofReal, ← outer_hermitian N φ i j hi hj]
  have hform : ∀ v, form N Y v = normSq (inner N ξ v) + (sum N (fun i => D i * normSq (v i)) + -(θ * normSq (inner N φ v))) := by
    intro v
    rw [form_add N (outer ξ) (fun i j => diag D i j + -(ofReal θ * outer φ i j)), form_add N (diag D) (fun i j => -(ofReal θ * outer φ i j)),
      form_neg, form_scale, form_outer, form_outer, form_diag]
  have h2 : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
  refine ⟨Y, ((2 : Int) : K)⁻¹ * (θ * m), hYh, mul_pos _ _ (inv_pos h2) (mul_pos _ _ t0 m0), ?_, ?_, ?_, ?_⟩
  · intro v
    rw [hform]
    -- split the kept indices into the fixed ones and the others
    let ψ := restrict (fun i => kept i && !fixed i) x
    have hsplit : inner N ξ v = inner N φ v + inner N ψ v := by
      unfold inner; rw [← sum_add]; apply sum_congr; intro i _
      simp only [ξ, φ, ψ, restrict]
      cases h1 : fixed i
      · cases kept i <;> simp [conj_zero, zero_mul, add_zero, zero_add]
      · simp [hF i h1, conj_zero, zero_mul, add_zero]
    have hv0 := energy_nonneg N v
    -- the other kept indices
    let G : K := sum N fun i => if kept i && !fixed i then normSq (v i) else 0
    have hψ : normSq (inner N ψ v) ≤ energy N x * G := by
      have e1 : inner N ψ v = inner N ψ (restrict (fun i => kept i && !fixed i) v) := by
        unfold inner; apply sum_congr; intro i _
        simp only [ψ, restrict]
        by_cases h : (kept i && !fixed i) = true
        · simp only [if_pos h]
        · simp only [if_neg h]; rw [conj_zero, zero_mul, zero_mul]
      rw [e1]
      refine le_trans (cauchy_schwarz _ _ _) ?_
      rw [energy_restrict N _ v]
      refine mul_le_mul_right ?_ ?_
      · rw [energy_restrict]; exact partEnergy_le _ _ _
      · rw [← energy_restrict]; exact energy_nonneg _ _
    have hsp := spread N (fun i => conj (φ i) * v i) (inner N ψ v)
    rw [show sum N (fun i => conj (φ i) * v i) = inner N φ v from rfl, ← hsplit] at hsp
    -- pointwise lower bound of the diagonal part
    have hdiag : θ * m * energy N v ≤ ((2 : Int) : K) * (sum N fun i => D i * normSq (v i)) +
        -(θ * (sum N fun i => normSq (conj (φ i) * v i))) + -(θ * (c + -1) * G) := by
      simp only [energy, G]
      rw [← sum_mul_left, ← sum_mul_left, ← sum_mul_left, ← sum_mul_left, ← sum_neg, ← sum_neg, ← sum_add, ← sum_add]
      apply sum_le_sum; intro i hi
      have hvi := normSq_nonneg (v i)
      have hθv := mul_nonneg (le_of_lt t0) hvi
      simp only [D, φ, restrict]
      cases h1 : fixed i
      · cases h3 : kept i
        · simp only [Bool.false_and, Bool.false_eq_true, if_false]
          rw [conj_zero, zero_mul, normSq_zero]
          refine nonneg_comb (add_nonneg (mul_nonneg hθv (sub_nonneg m1)) hθv) ?_
          rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring
        · simp only [Bool.true_and, Bool.not_false, if_true, Bool.false_eq_true, if_false]
          rw [conj_zero, zero_mul, normSq_zero]
          refine nonneg_comb (add_nonneg (mul_nonneg hθv (sub_nonneg m1)) (mul_nonneg hθv (le_of_lt hcp))) ?_
          rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring
      · simp only [if_true, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
        rw [normSq_mul, normSq_conj]
        refine nonneg_comb (mul_nonneg hθv (sub_nonneg (hm i hi))) ?_
        rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring
    have hG0 : 0 ≤ G := by rw [show G = energy N (restrict (fun i => kept i && !fixed i) v) from (energy_restrict _ _ _).symm]; exact energy_nonneg _ _
    -- assemble, everything multiplied by 2
    have f1 := mul_nonneg (le_of_lt t0) (sub_nonneg hsp)
    have f2 := mul_nonneg (mul_nonneg (le_of_lt t0) hc0) (sub_nonneg hψ)
    have f3 := mul_nonneg (mul_nonneg (le_of_lt h2) (sub_nonneg t1)) (normSq_nonneg (inner N ξ v))
    have f4 := add_nonneg (add_nonneg (add_nonneg f1 f2) f3) (sub_nonneg hdiag)
    have f5 := mul_nonneg (le_of_lt (inv_pos h2)) f4
    refine nonneg_comb f5 ?_
    have e2 := inv_mul (ne_of_gt h2)
    simp only [c]
    generalize sum N (fun i => D i * normSq (v i)) = d1
    generalize sum N (fun i => normSq (conj (φ i) * v i)) = d2
    exact comb_mul (-(normSq (inner N ξ v) + (d1 + -(θ * normSq (inner N φ v))))) e2 (by cring)
  · have ht : trace N Y ≤ partEnergy N kept x + θ * (natCast N * c) := by
      rw [show θ * (natCast N * c) = sum N fun _ => θ * c by rw [sum_const]; cring]
      unfold trace partEnergy; rw [← sum_add]
      apply sum_le_sum; intro i _
      simp only [Y, outer, diag, D, ξ, φ, restrict, if_true]
      have hθc := mul_nonneg (le_of_lt t0) (le_of_lt hcp)
      cases h1 : fixed i
      · cases h3 : kept i
        · simp only [Bool.false_eq_true, if_false]
          refine nonneg_comb (mul_nonneg (le_of_lt t0) (sub_nonneg hc)) ?_
          simp only [add_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, zero_re, zero_im]; cring
        · simp only [Bool.false_eq_true, if_false, if_true]
          right; unfold normSq
          simp only [add_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, zero_re, zero_im]; cring
      · simp only [hF i h1, if_true]
        refine nonneg_comb hθc ?_
        unfold normSq
        simp only [add_re, neg_re, mul_re, mul_im, ofReal_re, ofReal_im, conj_re, conj_im, zero_re, zero_im]; cring
    exact lt_of_le_of_lt ht (add_lt_add_left _ _ _ t3)
  · intro i hi
    simp only [Y, outer, diag, D, ξ, φ, restrict, hi, hF i hi, if_true]
    rw [ofReal_mul, ← mul_conj]; cring
  · intro i j hij hi hj h
    simp only [Y, outer, diag, D, ξ, φ, restrict, hi, hj, if_neg hij, if_true]
    rcases h with h | h <;> simp only [h, Bool.false_eq_true, if_false]
    · cring
    · rw [conj_zero]; cring

end STliFT
