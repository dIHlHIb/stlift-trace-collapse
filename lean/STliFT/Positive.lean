import STliFT.Link
/-!
# Positive definite matrices

Cauchy–Schwarz, the stability of positive definiteness under `Y ↦ Y + (x+h)(x+h)* - x x*`, and a
criterion for integer matrices: a sum of squares plus a diagonally dominant matrix.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- `Σ conj (x i) * v i`. -/
def inner (N : Nat) (x v : Nat → Cx K) : Cx K := sum N fun i => conj (x i) * v i

theorem inner_add (N : Nat) (x h v : Nat → Cx K) :
    inner N (fun i => x i + h i) v = inner N x v + inner N h v := by
  unfold inner; rw [← sum_add]; exact sum_congr fun i _ => by rw [conj_add, add_mul]

theorem energy_nonneg (N : Nat) (x : Nat → Cx K) : 0 ≤ energy N x := sum_nonneg fun _ _ => normSq_nonneg _

theorem energy_pos {N : Nat} {v : Nat → Cx K} (h : ∃ i, i < N ∧ v i ≠ 0) : 0 < energy N v := by
  obtain ⟨i, hi, hv⟩ := h
  exact sum_pos (fun _ _ => normSq_nonneg _) hi (normSq_pos hv)

theorem cauchy_schwarz (N : Nat) (x v : Nat → Cx K) :
    normSq (inner N x v) ≤ energy N x * energy N v := by
  have key : ∀ (e : K) (a : Cx K), (sum N fun i => normSq (ofReal e * v i + -(x i * a))) =
      e * e * energy N v + -(((2 : Int) : K) * e * (inner N x v * conj a).re) + normSq a * energy N x := by
    intro e a
    unfold energy inner
    rw [← sum_mul_right, sum_re, ← sum_mul_left, ← sum_mul_left, ← sum_mul_left, ← sum_neg, ← sum_add, ← sum_add]
    apply sum_congr; intro i _
    unfold normSq
    simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, conj_re, conj_im, ofReal_re, ofReal_im]
    cring
  have h := key (energy N x) (inner N x v)
  have h0 : (0 : K) ≤ sum N fun i => normSq (ofReal (energy N x) * v i + -(x i * inner N x v)) :=
    sum_nonneg fun _ _ => normSq_nonneg _
  rw [h, mul_conj, ofReal_re] at h0
  rcases energy_nonneg N x with hp | hz
  · have h1 : 0 ≤ energy N x * (energy N x * energy N v + -normSq (inner N x v)) := by
      rw [show energy N x * (energy N x * energy N v + -normSq (inner N x v)) =
        energy N x * energy N x * energy N v + -(((2 : Int) : K) * energy N x * normSq (inner N x v)) + normSq (inner N x v) * energy N x by cring]
      exact h0
    have h2 := mul_nonneg (le_of_lt (inv_pos hp)) h1
    rw [← mul_assoc, inv_mul (ne_of_gt hp), one_mul] at h2
    exact nonneg_comb h2 rfl
  · have hx : ∀ i, i < N → x i = 0 := by
      intro i hi
      apply Classical.byContradiction; intro hne
      have := energy_pos ⟨i, hi, hne⟩
      rw [← hz] at this; exact lt_irrefl _ this
    have : inner N x v = 0 := sum_eq_zero fun i hi => by rw [hx i hi, conj_zero, zero_mul]
    rw [this, normSq_zero, ← hz, zero_mul]; exact le_refl _

theorem form_congr {N : Nat} {Y Z : Nat → Nat → Cx K} (h : ∀ i j, i < N → j < N → Y i j = Z i j)
    (v : Nat → Cx K) : form N Y v = form N Z v := by
  unfold form; rw [sum_congr fun i hi => sum_congr fun j hj => by rw [h i j hi hj]]

theorem form_add (N : Nat) (Y Z : Nat → Nat → Cx K) (v : Nat → Cx K) :
    form N (fun i j => Y i j + Z i j) v = form N Y v + form N Z v := by
  unfold form
  rw [← add_re, ← sum_add]; congr 1
  exact sum_congr fun i _ => by rw [← sum_add]; exact sum_congr fun j _ => by cring

theorem form_neg (N : Nat) (Y : Nat → Nat → Cx K) (v : Nat → Cx K) :
    form N (fun i j => -Y i j) v = -form N Y v := by
  unfold form
  rw [← neg_re, ← sum_neg]; congr 1
  exact sum_congr fun i _ => by rw [← sum_neg]; exact sum_congr fun j _ => by cring

theorem form_scale (N : Nat) (c : K) (Y : Nat → Nat → Cx K) (v : Nat → Cx K) :
    form N (fun i j => ofReal c * Y i j) v = c * form N Y v := by
  unfold form
  rw [show c * (sum N fun i => sum N fun j => conj (v i) * Y i j * v j).re =
    (ofReal c * sum N fun i => sum N fun j => conj (v i) * Y i j * v j).re by
      rw [mul_re, ofReal_re, ofReal_im]; cring, ← sum_mul_left]; congr 1
  exact sum_congr fun i _ => by rw [← sum_mul_left]; exact sum_congr fun j _ => by cring

theorem form_outer (N : Nat) (x v : Nat → Cx K) : form N (outer x) v = normSq (inner N x v) := by
  unfold form
  have : (sum N fun i => sum N fun j => conj (v i) * outer x i j * v j) = conj (inner N x v) * inner N x v := by
    rw [show conj (inner N x v) = sum N fun i => conj (v i) * x i by
      unfold inner; rw [sum_conj]; exact sum_congr fun i _ => by rw [conj_mul, conj_conj, mul_comm], inner, ← sum_mul_sum]
    exact sum_congr fun i _ => sum_congr fun j _ => by unfold outer; cring
  rw [this, mul_comm, mul_conj, ofReal_re]

/-- Real diagonal matrix. -/
def diag (d : Nat → K) : Nat → Nat → Cx K := fun i j => if i = j then ofReal (d i) else 0

theorem form_diag (N : Nat) (d : Nat → K) (v : Nat → Cx K) :
    form N (diag d) v = sum N fun i => d i * normSq (v i) := by
  unfold form
  rw [sum_re]
  apply sum_congr; intro i hi
  rw [sum_single (a := i) hi fun j _ hj => by rw [diag, if_neg (Ne.symm hj)]; cring, diag, if_pos rfl]
  unfold normSq
  simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]; cring

theorem diag_hermitian (N : Nat) (d : Nat → K) : Hermitian N (diag d) := by
  intro i j _ _; unfold diag
  by_cases h : i = j
  · subst h; rw [if_pos rfl, conj_ofReal]
  · rw [if_neg h, if_neg (Ne.symm h), conj_zero]

theorem Hermitian.add {N : Nat} {Y Z : Nat → Nat → Cx K} (h : Hermitian N Y) (h2 : Hermitian N Z) :
    Hermitian N fun i j => Y i j + Z i j := fun i j hi hj => by
  show _ = conj (Y j i + Z j i); rw [conj_add, ← h i j hi hj, ← h2 i j hi hj]
theorem Hermitian.neg {N : Nat} {Y : Nat → Nat → Cx K} (h : Hermitian N Y) :
    Hermitian N fun i j => -Y i j := fun i j hi hj => by
  show _ = conj (-Y j i); rw [conj_neg, ← h i j hi hj]

theorem posDef_of_margin {N : Nat} {Y : Nat → Nat → Cx K} {μ : K} (hY : Hermitian N Y) (h0 : 0 < μ)
    (h : ∀ v, μ * energy N v ≤ form N Y v) : PosDef N Y :=
  ⟨hY, fun v hv => lt_of_lt_of_le (mul_pos _ _ h0 (energy_pos hv)) (h v)⟩

theorem PosDef.posSemidef {N : Nat} {Y : Nat → Nat → Cx K} (h : PosDef N Y) : PosSemidef N Y := by
  refine ⟨h.1, fun v => ?_⟩
  by_cases hv : ∃ i, i < N ∧ v i ≠ 0
  · exact le_of_lt (h.2 v hv)
  · right
    have h0 : ∀ i, i < N → v i = 0 := fun i hi => Classical.byContradiction fun e => hv ⟨i, hi, e⟩
    unfold form
    rw [sum_eq_zero fun i hi => sum_eq_zero fun j hj => by rw [h0 j hj, mul_zero]]; rfl

theorem outer_posSemidef (N : Nat) (x : Nat → Cx K) : PosSemidef N (outer x) :=
  ⟨outer_hermitian N x, fun v => by rw [form_outer]; exact normSq_nonneg _⟩

theorem trace_outer (N : Nat) (x : Nat → Cx K) : trace N (outer x) = energy N x :=
  sum_congr fun i _ => by rw [outer, mul_conj, ofReal_re]

/-- The competitor moved along with the signal. -/
def shifted (Y : Nat → Nat → Cx K) (x h : Nat → Cx K) : Nat → Nat → Cx K := fun i j =>
  Y i j + (outer (fun k => x k + h k) i j - outer x i j)

theorem shifted_hermitian {N : Nat} {Y : Nat → Nat → Cx K} (hY : Hermitian N Y) (x h : Nat → Cx K) :
    Hermitian N (shifted Y x h) :=
  hY.add ((outer_hermitian N _).add (outer_hermitian N x).neg)

theorem shifted_trace (N : Nat) (Y : Nat → Nat → Cx K) (x h : Nat → Cx K) :
    trace N (shifted Y x h) = trace N Y + (energy N (fun k => x k + h k) + -energy N x) := by
  rw [← trace_outer, ← trace_outer]
  unfold trace; rw [← sum_neg, ← sum_add, ← sum_add]; rfl

theorem autocorr_add (s : Shape) (w : Nat → Cx K) (Y Z : Nat → Nat → Cx K) (r d : Nat) :
    autocorr s w (fun i j => Y i j + Z i j) r d = autocorr s w Y r d + autocorr s w Z r d := by
  unfold autocorr; rw [← sum_add]; exact sum_congr fun i _ => mul_add _ _ _
theorem autocorr_neg (s : Shape) (w : Nat → Cx K) (Y : Nat → Nat → Cx K) (r d : Nat) :
    autocorr s w (fun i j => -Y i j) r d = -autocorr s w Y r d := by
  unfold autocorr; rw [← sum_neg]; exact sum_congr fun i _ => by cring

theorem shifted_autocorr (s : Shape) (w : Nat → Cx K) {Y : Nat → Nat → Cx K} {x : Nat → Cx K} (h : Nat → Cx K)
    {r d : Nat} (e : autocorr s w Y r d = autocorr s w (outer x) r d) :
    autocorr s w (shifted Y x h) r d = autocorr s w (outer fun k => x k + h k) r d := by
  have h1 := autocorr_add s w Y (fun i j => outer (fun k => x k + h k) i j + -outer x i j) r d
  have h2 := autocorr_add s w (outer fun k => x k + h k) (fun i j => -outer x i j) r d
  rw [h2, autocorr_neg, e] at h1
  exact h1.trans (by cring)

/-- Moving the signal by `h` costs at most `l e + ρ / l` in the margin. -/
theorem shifted_margin {N : Nat} {Y : Nat → Nat → Cx K} {x h : Nat → Cx K} {μ e ρ l : K}
    (hm : ∀ v, μ * energy N v ≤ form N Y v) (he : energy N x ≤ e)
    (hρ : energy N h ≤ ρ) (hl : 0 < l) (v : Nat → Cx K) :
    (μ + -(l * e + l⁻¹ * ρ)) * energy N v ≤ form N (shifted Y x h) v := by
  have hf : form N (shifted Y x h) v =
      form N Y v + (normSq (inner N x v + inner N h v) + -normSq (inner N x v)) := by
    rw [← inner_add, ← form_outer, ← form_outer, ← form_neg, ← form_add, ← form_add]; rfl
  rw [hf]
  generalize ha : inner N x v = a
  generalize hb : inner N h v = b
  have ha2 : normSq a ≤ e * energy N v := by
    rw [← ha]; exact le_trans (cauchy_schwarz _ _ _) (mul_le_mul_right he (energy_nonneg _ _))
  have hb2 : normSq b ≤ ρ * energy N v := by
    rw [← hb]; exact le_trans (cauchy_schwarz _ _ _) (mul_le_mul_right hρ (energy_nonneg _ _))
  have hli := inv_pos hl
  have h1 : 0 ≤ l⁻¹ * normSq (ofReal l * a + b) + normSq b :=
    add_nonneg (mul_nonneg (le_of_lt hli) (normSq_nonneg _)) (normSq_nonneg _)
  have h2 : l⁻¹ * normSq (ofReal l * a + b) + normSq b =
      l * normSq a + l⁻¹ * normSq b + (normSq (a + b) + -normSq a) := by
    unfold normSq
    simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im]
    exact comb_mul ((l * (a.re * a.re + a.im * a.im) + ((2 : Int) : K) * (a.re * b.re + a.im * b.im))) (inv_mul (ne_of_gt hl)) (by cring)
  rw [h2] at h1
  have h3 := add_nonneg (add_nonneg (add_nonneg h1 (sub_nonneg (hm v)))
    (mul_nonneg (le_of_lt hl) (sub_nonneg ha2))) (mul_nonneg (le_of_lt hli) (sub_nonneg hb2))
  exact nonneg_comb h3 (by cring)

/-- Quantitative stability of positive definiteness: `l e + ρ / l < μ` suffices. -/
theorem shifted_posDef {N : Nat} {Y : Nat → Nat → Cx K} {x h : Nat → Cx K} {μ e ρ l : K}
    (hY : Hermitian N Y) (hm : ∀ v, μ * energy N v ≤ form N Y v) (he : energy N x ≤ e)
    (hρ : energy N h ≤ ρ) (hl : 0 < l) (hs : l * e + l⁻¹ * ρ < μ) : PosDef N (shifted Y x h) :=
  posDef_of_margin (shifted_hermitian hY x h) (sub_pos hs) (shifted_margin hm he hρ hl)

/-! ## A certificate for integer matrices -/

/-- `Σ_j |E i j|` over `j ≠ i`, minus `E i i`. -/
def excess (N : Nat) (E : Nat → Nat → Int) (i : Nat) : Int :=
  sum N fun j => if i = j then -E i j else (E i j).natAbs

theorem dominant_nonneg {N : Nat} {E : Nat → Nat → Int} (hs : ∀ i, i < N → ∀ j, j < N → E i j = E j i)
    (hd : ∀ i, i < N → excess N E i ≤ 0) (v : Nat → Cx K) :
    0 ≤ form N (fun i j => ofReal (E i j : K)) v := by
  let g : Nat → Nat → Int := fun i j => if i = j then -E i j else (E i j).natAbs
  have gs : ∀ i, i < N → ∀ j, j < N → g i j = g j i := by
    intro i hi j hj
    simp only [g]
    by_cases h : i = j
    · subst h; rfl
    · rw [if_neg h, if_neg (Ne.symm h), hs i hi j hj]
  have term : ∀ i j, 0 ≤ ((2 : Int) : K) * (conj (v i) * ofReal (E i j : K) * v j).re +
      (g i j : K) * (normSq (v i) + normSq (v j)) := by
    intro i j
    simp only [g]
    by_cases h : i = j
    · subst h; rw [if_pos rfl]; right; rw [cast_neg]; unfold normSq
      simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im]; cring
    · rw [if_neg h]
      have hn : (0 : K) ≤ (((E i j).natAbs : Int) : K) := cast_nonneg (by omega)
      rcases Int.natAbs_eq (E i j) with e | e
      · have := mul_nonneg hn (normSq_nonneg (v i + v j))
        rw [show ((E i j : Int) : K) = (((E i j).natAbs : Int) : K) from congrArg _ e]
        refine le_trans this (le_of_eq ?_)
        unfold normSq
        simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, add_re, add_im]; cring
      · have := mul_nonneg hn (normSq_nonneg (v i + -v j))
        rw [show ((E i j : Int) : K) = -(((E i j).natAbs : Int) : K) from (congrArg _ e).trans (cast_neg _)]
        refine le_trans this (le_of_eq ?_)
        unfold normSq
        simp only [mul_re, mul_im, conj_re, conj_im, ofReal_re, ofReal_im, add_re, add_im, neg_re, neg_im]; cring
  have total := sum_nonneg fun i (_ : i < N) => sum_nonneg fun j (_ : j < N) => term i j
  have rows : (sum N fun i => sum N fun j => (g i j : K) * (normSq (v i) + normSq (v j))) =
      ((2 : Int) : K) * sum N fun i => (excess N E i : K) * normSq (v i) := by
    have h1 : (sum N fun i => sum N fun j => (g i j : K) * normSq (v i)) = sum N fun i => (excess N E i : K) * normSq (v i) := by
      apply sum_congr; intro i _
      rw [sum_mul_right, sum_cast]; rfl
    have h2 : (sum N fun i => sum N fun j => (g i j : K) * normSq (v j)) = sum N fun i => (excess N E i : K) * normSq (v i) := by
      rw [sum_comm, ← h1]
      exact sum_congr fun i hi => sum_congr fun j hj => by rw [gs j hj i hi]
    rw [sum_congr fun i _ => by rw [sum_congr fun j _ => mul_add _ _ _, sum_add], sum_add, h1, h2]; cring
  have neg : 0 ≤ -(sum N fun i => (excess N E i : K) * normSq (v i)) := by
    rw [← sum_neg]
    refine sum_nonneg fun i hi => ?_
    rw [← neg_mul, ← cast_neg]
    exact mul_nonneg (cast_nonneg (by have := hd i hi; omega)) (normSq_nonneg _)
  rw [sum_congr fun i _ => by rw [sum_add, sum_mul_left], sum_add, sum_mul_left, rows,
    show (sum N fun i => sum N fun j => (conj (v i) * ofReal (E i j : K) * v j).re) = form N (fun i j => ofReal (E i j : K)) v by
      unfold form; rw [sum_re]; exact sum_congr fun i _ => (sum_re _ _).symm] at total
  have two : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
  have h3 := add_nonneg total (mul_nonneg (le_of_lt two) neg)
  have h4 := mul_nonneg (le_of_lt (inv_pos two)) h3
  refine le_trans h4 (le_of_eq ?_)
  exact comb_mul (form N (fun i j => ofReal (E i j : K)) v) (inv_mul (ne_of_gt two)) (by cring)

theorem form_sum (N M : Nat) (Y : Nat → Nat → Nat → Cx K) (v : Nat → Cx K) :
    form N (fun i j => sum M fun l => Y l i j) v = sum M fun l => form N (Y l) v := by
  induction M with
  | zero =>
    unfold form
    rw [sum_eq_zero fun i _ => sum_eq_zero fun j _ => by
      dsimp only; rw [sum_zero, mul_zero, zero_mul]]; rfl
  | succ M ih => rw [sum_succ, ← ih, ← form_add]; rfl

/-- `k G = Rᵀ R + E` with `E` diagonally dominant implies that `G` is positive semidefinite. -/
theorem certificate {N : Nat} {G R : Nat → Nat → Int} {k : Int} (hk : 0 < k)
    (hs : ∀ i, i < N → ∀ j, j < N → G i j = G j i)
    (hd : ∀ i, i < N → excess N (fun i j => k * G i j - sum N fun l => R l i * R l j) i ≤ 0) (v : Nat → Cx K) :
    0 ≤ form N (fun i j => ofReal (G i j : K)) v := by
  have h1 := dominant_nonneg (K := K) (E := fun i j => k * G i j - sum N fun l => R l i * R l j)
    (fun i hi j hj => by
      show k * G i j - _ = k * G j i - _
      rw [hs i hi j hj, show (sum N fun l => R l i * R l j) = sum N fun l => R l j * R l i from
        congrArg _ (funext fun l => Int.mul_comm _ _)]) hd v
  have h2 : 0 ≤ sum N fun l => form N (outer fun i => ofReal (R l i : K)) v :=
    sum_nonneg fun l _ => by rw [form_outer]; exact normSq_nonneg _
  rw [← form_sum] at h2
  have h3 := add_nonneg h1 h2
  rw [← form_add] at h3
  have hkp : (0 : K) < (k : K) := cast_pos hk
  have e : ∀ i j, i < N → j < N → ofReal (((k * G i j - sum N fun l => R l i * R l j : Int)) : K) +
      (sum N fun l => outer (fun i => ofReal (R l i : K)) i j) = ofReal (k : K) * ofReal (G i j : K) := by
    intro i j _ _
    rw [Int.sub_eq_add_neg, cast_add, cast_neg, cast_mul, ofReal_add, ofReal_neg, ofReal_mul, ← sum_cast, sum_ofReal]
    rw [sum_congr (f := fun l => outer (fun i => ofReal (R l i : K)) i j) (g := fun l => ofReal ((R l i * R l j : Int) : K))
      fun l _ => by unfold outer; dsimp only; rw [conj_ofReal, cast_mul, ofReal_mul]]
    cring
  rw [form_congr e, form_scale] at h3
  have h4 := mul_nonneg (le_of_lt (inv_pos hkp)) h3
  rwa [← mul_assoc, inv_mul (ne_of_gt hkp), one_mul] at h4

end STliFT
