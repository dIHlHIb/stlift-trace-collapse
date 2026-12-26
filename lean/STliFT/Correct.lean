import STliFT.Solve
/-!
# Section 5: the correction matrix
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- Forward substitution, `p r = h r - t⁴⁰ p (r - 1)`. -/
def forward (t : K) (h : Nat → K) : Nat → K
  | 0 => 0
  | r + 1 => h (r + 1) + -(t ^ 40 * forward t h r)

/-- Change of the last `Q` diagonal. -/
def lastQ (T : Nat) (t : K) (h : Nat → K) : K :=
  (1 + -t ^ 70)⁻¹ * ((t ^ 10)⁻¹ * h (T + 1) + -(t ^ 30 * forward t h T))

/-- Changes of the `P` diagonals. -/
def diagP (T : Nat) (t : K) (h : Nat → K) (r : Nat) : K :=
  if r = T then forward t h T + -(t ^ 40 * lastQ T t h) else forward t h r

theorem Small.pow_lt {t : K} (h : Small t) : 0 ≤ (1 + -t ^ 70)⁻¹ ∧ (1 + -t ^ 70)⁻¹ ≤ ((2 : Int) : K) ∧ 1 + -t ^ 70 ≠ 0 := by
  have h1 : t ^ 70 ≤ t := by
    have := pow_le_pow h.1 h.le_one (m := 1) (n := 70) (by decide)
    rwa [show t ^ 1 = t by cring] at this
  have two : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
  have h2 : 1 ≤ ((2 : Int) : K) * (1 + -t ^ 70) := by
    refine nonneg_comb (add_nonneg (sub_nonneg h.2) (mul_nonneg (le_of_lt two) (sub_nonneg h1))) ?_
    generalize t ^ 70 = a
    rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring
  have h3 : 0 < 1 + -t ^ 70 := by
    have h5 := mul_pos _ _ (inv_pos two) (lt_of_lt_of_le zero_lt_one h2)
    rwa [← mul_assoc, inv_mul (ne_of_gt two), one_mul] at h5
  have h4 := inv_pos h3
  refine ⟨le_of_lt h4, ?_, ne_of_gt h3⟩
  have := mul_le_mul_left h2 (le_of_lt h4)
  rw [mul_one, mul_left_comm, inv_mul (ne_of_gt h3), mul_one] at this
  exact this

theorem diag_equations {T : Nat} (hT : 1 ≤ T) {t : K} (ht : Small t) (h : Nat → K) :
    (∀ r, r < T → diagP T t h (r + 1) + t ^ 40 * (if r = 0 then 0 else diagP T t h r) +
        (if r + 1 = T then t ^ 40 * lastQ T t h else 0) = h (r + 1)) ∧
      t ^ 40 * diagP T t h T + t ^ 10 * lastQ T t h = h (T + 1) := by
  constructor
  · intro r hr
    have e : (if r = 0 then 0 else diagP T t h r) = forward t h r := by
      by_cases h0 : r = 0
      · subst h0; rfl
      · rw [if_neg h0]; unfold diagP; rw [if_neg (by omega)]
    rw [e]
    unfold diagP
    by_cases h1 : r + 1 = T
    · subst h1
      rw [if_pos rfl, if_pos rfl]; simp only [forward]; cring
    · rw [if_neg h1, if_neg h1]; simp only [forward]; cring
  · have h1 := mul_inv _ ht.pow_lt.2.2
    have h2 := mul_inv _ (ne_of_gt (pow_pos ht.1 10))
    unfold diagP; rw [if_pos rfl]
    have h3 : (1 + -t ^ 70) * lastQ T t h = (t ^ 10)⁻¹ * h (T + 1) + -(t ^ 30 * forward t h T) := by
      unfold lastQ; rw [← mul_assoc, h1, one_mul]
    generalize lastQ T t h = q at *
    have h4 := congrArg (t ^ 10 * ·) h3
    dsimp only at h4
    rw [mul_add (t ^ 10) ((t ^ 10)⁻¹ * _), ← mul_assoc (t ^ 10) (t ^ 10)⁻¹, h2, one_mul] at h4
    exact comb h4 (by cring)

section
variable {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)

open Classical in
/-- Positions `i, i + d ∈ S`, first index. -/
noncomputable def short (S : Nat → Bool) (d : Nat) : Nat := if h : ∃ i, S i = true ∧ S (i + d) = true then Classical.choose h else 0

/-- The old position of a pair in `S` in two neighbouring blocks at distance `d`. -/
noncomputable def cross (L : Nat) (S : Nat → Bool) (d : Nat) : Nat := if d < L then short S (L - d) + (L - d) else short S (d - L)

include A in
theorem short_spec {d : Nat} (hd : d < L) : S (short S d) = true ∧ S (short S d + d) = true := by
  have h := A.diff d hd
  unfold short; rw [dif_pos h]; exact Classical.choose_spec h

include A in
theorem cross_spec {d : Nat} (h1 : 1 ≤ d) (hd : d < 2 * L) :
    S (cross L S d) = true ∧ ∃ j, S j = true ∧ cross L S d + d = L + j := by
  unfold cross
  by_cases h : d < L
  · rw [if_pos h]
    obtain ⟨a, b⟩ := short_spec A (d := L - d) (by omega)
    exact ⟨b, _, a, by omega⟩
  · rw [if_neg h]
    obtain ⟨a, b⟩ := short_spec A (d := d - L) (by omega)
    exact ⟨a, _, b, by omega⟩

/-- Correction in block 1 at a lag below `L`. -/
def alpha (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (d : Nat) (t : K) : Cx K :=
  ofReal (t ^ 4)⁻¹ * rho L T S P Q E 1 d t
/-- Correction in the last block at a lag below `L`. -/
def beta (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (d : Nat) (t : K) : Cx K :=
  ofReal (t ^ 12)⁻¹ * rho L T S P Q E (T + 1) d t
/-- What the corrections in block 1 and in the last block add to frame `r`, `2 ≤ r ≤ T`. -/
def spill (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (r d : Nat) (t : K) : Cx K :=
  if d < L then (if r = 2 then ofReal (t ^ 12) * alpha L T S P Q E d t else 0) +
    (if r = T then ofReal (t ^ 4) * beta L T S P Q E d t else 0) else 0
/-- Correction between the blocks `r - 1` and `r`. -/
def gamma (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (r d : Nat) (t : K) : Cx K :=
  ofReal (t ^ 8)⁻¹ * (rho L T S P Q E r d t + -spill L T S P Q E r d t)

/-- Real parts of the residuals at lag zero. -/
def resid (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (t : K) (r : Nat) : K :=
  (rho L T S P Q E r 0 t).re

/-- Diagonal corrections. -/
def corrDiag (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (t : K) (i : Nat) : Cx K :=
  (sum T fun q => pt (idx L (q + 1) P) (ofReal (diagP T t (resid L T S P Q E t) (q + 1))) i) +
    pt (idx L T Q) (ofReal (lastQ T t (resid L T S P Q E t))) i

/-- Corrections of the entries `(i, i + d)`, `d ≥ 1`. -/
noncomputable def corrLag (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (t : K) (d i : Nat) : Cx K :=
  if d < 2 * L then
    (if d < L then pt (idx L 1 (short S d)) (alpha L T S P Q E d t) i + pt (idx L T (short S d)) (beta L T S P Q E d t) i else 0) +
      sum (T - 1) fun q => pt (idx L (q + 1) (cross L S d)) (gamma L T S P Q E (q + 2) d t) i
  else 0

/-- The correction matrix. -/
noncomputable def corr (L T : Nat) (S : Nat → Bool) (P Q : Nat) (E : Nat → Nat → Cx K) (t : K) (i j : Nat) : Cx K :=
  if i = j then corrDiag L T S P Q E t i
  else if i < j then corrLag L T S P Q E t (j - i) i else conj (corrLag L T S P Q E t (i - j) j)

theorem pt_conj (a : Nat) (c : K) (i : Nat) : conj (pt a (ofReal c) i) = pt a (ofReal c) i := by
  unfold pt; split
  · exact conj_ofReal c
  · exact conj_zero

theorem corr_hermitian (N : Nat) (E : Nat → Nat → Cx K) (t : K) : Hermitian N (corr L T S P Q E t) := by
  intro i j _ _
  unfold corr
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]; unfold corrDiag
    rw [conj_add, sum_conj, pt_conj]; congr 1
    exact sum_congr fun q _ => (pt_conj _ _ _).symm
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h1 : i < j
    · rw [if_pos h1, if_neg (by omega), conj_conj]
    · rw [if_neg h1, if_pos (by omega)]

variable {E : Nat → Nat → Cx K} (hE : Hermitian (T * L + 1) E)
  (hd : ∀ i, fixedSet L T P Q i = true → E i i = 0)
  (ho : ∀ i j, i ≠ j → keptSet L S P Q i = true → keptSet L S P Q j = true →
    (fixedSet L T P Q i = false ∨ fixedSet L T P Q j = false) → E i j = 0)

/-! ## Orders -/

include A hd in
theorem forward_order (r : Nat) : IsO 4 fun t => ofReal (forward t (resid L T S P Q E t) r) := by
  induction r with
  | zero => exact IsO.zero 4
  | succ r ih =>
    refine ((rho_diag_order A hd (r + 1)).1.re.add ((ih.pow_mul 40).weaken (l := 4) (by decide)).neg).congr fun t _ => ?_
    simp only [forward, resid, ofReal_add, ofReal_neg, ofReal_mul]

include A hd in
theorem lastQ_order : IsO 2 fun t => ofReal (lastQ T t (resid L T S P Q E t)) := by
  have h1 := (((rho_diag_order A hd (T + 1)).2.1 rfl).re.div (k := 2) 10)
  have h2 := ((forward_order A hd T).pow_mul 30).weaken (l := 2) (by decide)
  refine ((h1.add h2.neg).bounded (g := fun t => (1 + -t ^ 70)⁻¹) fun t ht => ⟨ht.pow_lt.1, ht.pow_lt.2.1⟩).congr fun t _ => ?_
  simp only [lastQ, resid, ofReal_add, ofReal_neg, ofReal_mul]

include A hd in
theorem diagP_order (r : Nat) : IsO 1 fun t => ofReal (diagP T t (resid L T S P Q E t) r) := by
  unfold diagP
  by_cases h : r = T
  · simp only [if_pos h]
    refine (((forward_order A hd T).weaken (l := 1) (by decide)).add
      (((lastQ_order A hd).pow_mul 40).weaken (l := 1) (by decide)).neg).congr fun t _ => ?_
    simp only [ofReal_add, ofReal_neg, ofReal_mul]
  · simp only [if_neg h]; exact (forward_order A hd r).weaken (by decide)

include A ho in
theorem alpha_order (d : Nat) (h1 : 1 ≤ d) : IsO 2 (alpha L T S P Q E d) :=
  (rho_order A ho 1 d h1 (by decide)).1.div (k := 2) 4
include A ho in
theorem beta_order (d : Nat) (h1 : 1 ≤ d) : IsO 8 (beta L T S P Q E d) :=
  ((rho_order A ho (T + 1) d h1 (by omega)).2 (by have := A.blocks; omega)).div (k := 8) 12

include A ho in
theorem spill_order (r d : Nat) (h1 : 1 ≤ d) : IsO 12 (spill L T S P Q E r d) := by
  unfold spill
  by_cases h : d < L
  · simp only [if_pos h]
    refine IsO.add ?_ ?_
    · by_cases h2 : r = 2
      · simp only [if_pos h2]; exact ((alpha_order A ho d h1).pow_mul 12).weaken (by decide)
      · simp only [if_neg h2]; exact IsO.zero _
    · by_cases h2 : r = T
      · simp only [if_pos h2]; exact ((beta_order A ho d h1).pow_mul 4).weaken (by decide)
      · simp only [if_neg h2]; exact IsO.zero _
  · simp only [if_neg h]; exact IsO.zero _

include A ho in
theorem gamma_order (r d : Nat) (h1 : 1 ≤ d) (hr : 2 ≤ r) : IsO 4 (gamma L T S P Q E r d) :=
  ((((rho_order A ho r d h1 (by omega)).2 hr).weaken (l := 12) (by decide)).add (spill_order A ho r d h1).neg).div (k := 4) 8

include A hd ho in
theorem corr_order (i j : Nat) : IsO 1 fun t => corr L T S P Q E t i j := by
  have lag : ∀ d i, 1 ≤ d → IsO 1 fun t => corrLag L T S P Q E t d i := by
    intro d i h1
    unfold corrLag
    by_cases h2 : d < 2 * L
    · simp only [if_pos h2]
      refine IsO.add ?_ (IsO.sum fun q _ => ((gamma_order A ho (q + 2) d h1 (by omega)).weaken (by decide)).pt _ _)
      by_cases h : d < L
      · simp only [if_pos h]
        exact (((alpha_order A ho d h1).weaken (by decide)).pt _ _).add (((beta_order A ho d h1).weaken (by decide)).pt _ _)
      · simp only [if_neg h]; exact IsO.zero _
    · simp only [if_neg h2]; exact IsO.zero _
  unfold corr
  by_cases h : i = j
  · simp only [if_pos h]
    exact (IsO.sum fun q _ => (diagP_order A hd (q + 1)).pt _ _).add (((lastQ_order A hd).weaken (by decide)).pt _ _)
  · simp only [if_neg h]
    by_cases h1 : i < j
    · simp only [if_pos h1]; exact lag _ _ (by omega)
    · simp only [if_neg h1]; exact (lag _ _ (by omega)).conj

/-! ## The frame equations -/

theorem coef_at (t : K) {i q j q' j' d : Nat} (h : At L i q j) (h' : At L (i + d) q' j') (r : Nat) :
    coef L T S P Q t r d i = (if r = q then ofReal (t ^ expNew S P j) else if r = q + 1 then ofReal (t ^ expOld S P Q j) else 0) *
      conj (if r = q' then ofReal (t ^ expNew S P j') else if r = q' + 1 then ofReal (t ^ expOld S P Q j') else 0) := by
  unfold coef; rw [frame_at t h r, frame_at t h' r]

/-- Weights of a pair with both positions in `S` in the same block. -/
theorem coef_same (t : K) {i q j j' d : Nat} (h : At L i q j) (h' : At L (i + d) q j') (hj : S j = true) (hj' : S j' = true) (r : Nat) :
    coef L T S P Q t r d i = if r = q then ofReal (t ^ 4) else if r = q + 1 then ofReal (t ^ 12) else 0 := by
  rw [coef_at t h h' r, (exp_S (P := P) (Q := Q) hj).1, (exp_S (P := P) (Q := Q) hj).2, (exp_S (P := P) (Q := Q) hj').1, (exp_S (P := P) (Q := Q) hj').2]
  by_cases c1 : r = q
  · simp only [if_pos c1, mul_powers]
  · by_cases c2 : r = q + 1
    · simp only [if_neg c1, if_pos c2, mul_powers]
    · simp only [if_neg c1, if_neg c2, zero_mul]

/-- Weights of a pair with both positions in `S` in neighbouring blocks. -/
theorem coef_cross (t : K) {i q j j' d : Nat} (h : At L i q j) (h' : At L (i + d) (q + 1) j') (hj : S j = true) (hj' : S j' = true) (r : Nat) :
    coef L T S P Q t r d i = if r = q + 1 then ofReal (t ^ 8) else 0 := by
  rw [coef_at t h h' r, (exp_S (P := P) (Q := Q) hj).1, (exp_S (P := P) (Q := Q) hj).2, (exp_S (P := P) (Q := Q) hj').1, (exp_S (P := P) (Q := Q) hj').2]
  by_cases c1 : r = q
  · simp only [if_neg (by omega : ¬ r = q + 1), if_neg (by omega : ¬ r = q + 1 + 1), conj_zero, mul_zero]
  · by_cases c2 : r = q + 1
    · simp only [if_neg c1, if_pos c2, mul_powers]
    · simp only [if_neg c1, if_neg c2, zero_mul]

theorem coef_zero (t : K) {i q j : Nat} (h : At L i q j) (r : Nat) :
    coef L T S P Q t r 0 i = if r = q then ofReal (t ^ (expNew S P j + expNew S P j)) else
      if r = q + 1 then ofReal (t ^ (expOld S P Q j + expOld S P Q j)) else 0 := by
  rw [coef_at (d := 0) t h h r]
  by_cases c1 : r = q
  · simp only [if_pos c1, mul_powers]
  · by_cases c2 : r = q + 1
    · simp only [if_neg c1, if_pos c2, mul_powers]
    · simp only [if_neg c1, if_neg c2, zero_mul]

theorem idx_lt {q j : Nat} (h1 : 1 ≤ q) (h2 : q ≤ T) (h3 : 1 ≤ j) (h4 : j ≤ L) : idx L q j < T * L + 1 := by
  have a := (at_idx h1 h3 h4).1
  have := Nat.mul_le_mul_right L h2
  omega

include A in
theorem corr_lag_eq {t : K} (ht : Small t) (ho : ∀ i j, i ≠ j → keptSet L S P Q i = true → keptSet L S P Q j = true →
    (fixedSet L T P Q i = false ∨ fixedSet L T P Q j = false) → E i j = 0) (r d : Nat) (hr : r < T + 2) (h1 : 1 ≤ d) (h2 : d < 2 * L) :
    autocorr (halfShape L T) (familyWindow L S P Q t) (corr L T S P Q E t) r d = rho L T S P Q E r d t := by
  have hT := A.blocks
  have hp := fun k => mul_inv _ (ne_of_gt (pow_pos ht.1 k))
  have cancel : ∀ k (z : Cx K), ofReal (t ^ k) * (ofReal (t ^ k)⁻¹ * z) = z := fun k z => by
    rw [← mul_assoc, ← ofReal_mul, hp, ofReal_one, one_mul]
  have e0 : autocorr (halfShape L T) (familyWindow L S P Q t) (corr L T S P Q E t) r d =
      sum (T * L + 1 - d) fun i => coef L T S P Q t r d i * corrLag L T S P Q E t d i := by
    apply sum_congr; intro i _
    unfold corr coef
    rw [if_neg (by omega), if_pos (by omega), show i + d - i = d by omega]
  -- the pairs in block 1 and in the last block
  have e1 : (sum (T * L + 1 - d) fun i => coef L T S P Q t r d i *
      (if d < L then pt (idx L 1 (short S d)) (alpha L T S P Q E d t) i + pt (idx L T (short S d)) (beta L T S P Q E d t) i else 0)) =
      if d < L then (if r = 1 then ofReal (t ^ 4) else if r = 2 then ofReal (t ^ 12) else 0) * alpha L T S P Q E d t +
        (if r = T then ofReal (t ^ 4) else if r = T + 1 then ofReal (t ^ 12) else 0) * beta L T S P Q E d t else 0 := by
    by_cases h : d < L
    · simp only [if_pos h, mul_add]
      obtain ⟨s1, s2⟩ := short_spec A h
      have b1 := A.sub _ s1
      have b2 := A.sub _ s2
      have at1 := fun q (hq : 1 ≤ q) => at_idx (L := L) hq b1.1 b1.2
      have at2 : ∀ q, 1 ≤ q → At L (idx L q (short S d) + d) q (short S d + d) := fun q hq => by
        have := (at1 q hq).1; exact ⟨by omega, b2⟩
      have lt : ∀ q, 1 ≤ q → q ≤ T → idx L q (short S d) < T * L + 1 - d := fun q hq hq' => by
        have := (at2 q hq).1; have := Nat.mul_le_mul_right L hq'; omega
      rw [sum_add, sum_pt (lt 1 (by omega) (by omega)), sum_pt (lt T (by omega) (by omega)),
        coef_same t (at1 1 (by omega)) (at2 1 (by omega)) s1 s2, coef_same t (at1 T (by omega)) (at2 T (by omega)) s1 s2]
    · simp only [if_neg h, mul_zero]; exact sum_eq_zero fun _ _ => rfl
  -- the pairs in neighbouring blocks
  have e2 : (sum (T * L + 1 - d) fun i => coef L T S P Q t r d i *
      sum (T - 1) fun q => pt (idx L (q + 1) (cross L S d)) (gamma L T S P Q E (q + 2) d t) i) =
      if 2 ≤ r ∧ r ≤ T then ofReal (t ^ 8) * gamma L T S P Q E r d t else 0 := by
    obtain ⟨s1, j, s2, s3⟩ := cross_spec A h1 h2
    have b1 := A.sub _ s1
    have b2 := A.sub _ s2
    have at1 := fun q => at_idx (L := L) (q := q + 1) (by omega) b1.1 b1.2
    have at2 : ∀ q, At L (idx L (q + 1) (cross L S d) + d) (q + 1 + 1) j := fun q => by
      have := (at1 q).1; have e : (q + 1 + 1) * L = (q + 1) * L + L := Nat.succ_mul _ _; exact ⟨by omega, b2⟩
    rw [sum_congr fun i _ => (sum_mul_left _ _ _).symm, sum_comm]
    rw [sum_congr (g := fun q => if q = r - 2 then (if 2 ≤ r then ofReal (t ^ 8) * gamma L T S P Q E r d t else 0) else 0) fun q hq => by
      have lt : idx L (q + 1) (cross L S d) < T * L + 1 - d := by
        have := (at2 q).1; have := Nat.mul_le_mul_right L (show q + 1 + 1 ≤ T by omega); omega
      rw [sum_pt lt, coef_cross t (at1 q) (at2 q) s1 s2]
      dsimp only
      by_cases c : r = q + 1 + 1
      · subst c; rw [if_pos rfl, if_pos (by omega), if_pos (by omega)]
      · rw [if_neg c, zero_mul]
        by_cases c2 : q = r - 2
        · rw [if_pos c2, if_neg (by omega)]
        · rw [if_neg c2]]
    rw [sum_if]
    by_cases c : 2 ≤ r ∧ r ≤ T
    · rw [if_pos c, if_pos (by omega), if_pos c.1]
    · rw [if_neg c]
      by_cases c1 : r - 2 < T - 1
      · rw [if_pos c1, if_neg (by omega)]
      · rw [if_neg c1]
  rw [e0]
  unfold corrLag
  simp only [if_pos h2, mul_add]
  rw [sum_add, e1, e2]
  by_cases hin : 2 ≤ r ∧ r ≤ T
  · rw [if_pos hin]
    unfold gamma; rw [cancel]
    unfold spill
    by_cases h : d < L
    · rw [if_pos h, if_pos h, if_neg (by omega : ¬ r = 1), if_neg (by omega : ¬ r = T + 1)]
      split <;> split <;> cring
    · rw [if_neg h, if_neg h]; cring
  · rw [if_neg hin, add_zero]
    by_cases h : d < L
    · rw [if_pos h]
      by_cases c0 : r = 0
      · rw [rho_boundary A ho r d h1 (Or.inl c0), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; cring
      · by_cases c1 : r = 1
        · subst c1
          rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
          unfold alpha; rw [cancel]; cring
        · have c2 : r = T + 1 := by omega
          subst c2
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
          unfold beta; rw [cancel]; cring
    · rw [if_neg h, rho_boundary A ho r d h1 (by omega)]

include A hE hd in
theorem corr_diag_eq {t : K} (ht : Small t) (r : Nat) (hr : r < T + 2) :
    autocorr (halfShape L T) (familyWindow L S P Q t) (corr L T S P Q E t) r 0 = rho L T S P Q E r 0 t := by
  have hT := A.blocks
  have e0 : autocorr (halfShape L T) (familyWindow L S P Q t) (corr L T S P Q E t) r 0 =
      sum (T * L + 1) fun i => coef L T S P Q t r 0 i * corrDiag L T S P Q E t i := by
    apply sum_congr; intro i _
    unfold corr coef
    rw [if_pos (by omega)]
  rw [e0, rho_real hE r t]
  show _ = ofReal (resid L T S P Q E t r)
  have hrow0 : resid L T S P Q E t 0 = 0 := by
    unfold resid; rw [(rho_diag_order A hd 0).2.2 rfl t]; rfl
  unfold corrDiag
  generalize resid L T S P Q E t = h at *
  simp only [mul_add]
  have atP := fun q => at_idx (L := L) (q := q + 1) (by omega) A.P_range.1 A.P_range.2
  have atQ := at_idx (L := L) (q := T) (by omega) A.Q_range.1 A.Q_range.2
  rw [sum_add, sum_pt (idx_lt (by omega) (by omega) A.Q_range.1 A.Q_range.2), coef_zero t atQ,
    (exp_Q A.Q_notin A.distinct).1, (exp_Q A.Q_notin A.distinct).2, sum_congr fun i _ => (sum_mul_left _ _ _).symm, sum_comm]
  rw [sum_congr (g := fun q => (if q = r - 1 then (if 1 ≤ r then ofReal (diagP T t h r) else 0) else 0) +
      (if q = r - 2 then (if 2 ≤ r then ofReal (t ^ 40 * diagP T t h (r - 1)) else 0) else 0)) fun q hq => by
    rw [sum_pt (idx_lt (by omega) (by omega) A.P_range.1 A.P_range.2), coef_zero t (atP q),
      (exp_P (Q := Q) A.P_notin).1, (exp_P (Q := Q) A.P_notin).2]
    dsimp only
    by_cases c : r = q + 1
    · subst c
      rw [if_pos rfl, if_pos (by omega), if_pos (by omega), pow_zero, ofReal_one, one_mul]
      by_cases c1 : q = q + 1 - 2
      · rw [if_pos c1, if_neg (by omega), add_zero]
      · rw [if_neg c1, add_zero]
    · rw [if_neg c]
      by_cases c2 : r = q + 1 + 1
      · subst c2
        rw [if_pos rfl, if_neg (by omega), if_pos (by omega), if_pos (by omega), zero_add, ofReal_mul]; rfl
      · rw [if_neg c2, zero_mul]
        by_cases c3 : q = r - 1
        · rw [if_pos c3, if_neg (by omega : ¬ 1 ≤ r)]
          by_cases c4 : q = r - 2
          · rw [if_pos c4, if_neg (by omega), add_zero]
          · rw [if_neg c4, add_zero]
        · rw [if_neg c3]
          by_cases c4 : q = r - 2
          · rw [if_pos c4, if_neg (by omega), add_zero]
          · rw [if_neg c4, add_zero]]
  rw [sum_add, sum_if, sum_if]
  obtain ⟨q1, q2⟩ := diag_equations (show 1 ≤ T by omega) ht h
  cases r with
  | zero =>
    simp only [if_neg (by omega : ¬ 1 ≤ 0), if_neg (by omega : ¬ 2 ≤ 0), if_neg (by omega : ¬ 0 = T), if_neg (by omega : ¬ 0 = T + 1), ite_self]
    rw [hrow0, ofReal_zero]; cring
  | succ r =>
    by_cases c : r < T
    · rw [← q1 r c, if_pos (by omega), if_pos (by omega), if_pos (by omega), if_neg (by omega : ¬ r + 1 = T + 1)]
      by_cases c0 : r = 0
      · subst c0
        rw [if_neg (by omega), if_neg (by omega), if_pos rfl, if_neg (by omega), mul_zero, add_zero, add_zero]
        simp only [ofReal_add, ofReal_zero]; cring
      · rw [if_pos (by omega), if_neg c0, show r + 1 - 1 = r by omega]
        by_cases c1 : r + 1 = T
        · rw [if_pos c1, if_pos c1]; simp only [ofReal_add, ofReal_mul]
        · rw [if_neg c1, if_neg c1]; simp only [ofReal_add, ofReal_zero, zero_mul]
    · have c1 : r = T := by omega
      subst c1
      rw [← q2, if_neg (by omega : ¬ r + 1 - 1 < r), if_pos (by omega), if_pos (by omega), if_neg (by omega), if_pos rfl, show r + 1 - 1 = r by omega]
      simp only [ofReal_add, ofReal_mul]; cring

end
end STliFT
