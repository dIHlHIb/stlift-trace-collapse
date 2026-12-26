import STliFT.Law
/-!
# Section 5, last part: small changes of the signal and of the window

The pivots of Section 5 also solve the frame equations for windows near `w(t)`, with complex taps.
The solution depends continuously on signal and window. So a positive definite matrix of smaller
trace exists for all pairs near a given pair.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-! ## Limits at a pair of perturbations -/

/-- `f h g → c` as `h → 0` in `C^N` and `g → 0` in `C^M`. -/
def Tends (N M : Nat) (f : (Nat → Cx K) → (Nat → Cx K) → Cx K) (c : Cx K) : Prop :=
  ∀ ε : K, 0 < ε → ∃ ρ : K, 0 < ρ ∧ ∀ h g, energy N h < ρ → energy M g < ρ → normSq (f h g + -c) < ε

section Tends
variable {N M : Nat} {f f' : (Nat → Cx K) → (Nat → Cx K) → Cx K} {c c' : Cx K}

theorem Tends.congr (h : Tends N M f c) (e : ∀ h g, f' h g = f h g) : Tends N M f' c := by
  rw [show f' = f from funext fun h => funext fun g => e h g]; exact h

theorem Tends.value (h : Tends N M f c) (e : c' = c) : Tends N M f c' := e ▸ h

theorem Tends.const (c : Cx K) : Tends N M (fun _ _ => c) c := fun ε hε =>
  ⟨1, zero_lt_one, fun _ _ _ _ => by dsimp only; rw [add_neg, normSq_zero]; exact hε⟩

theorem Tends.add (h : Tends N M f c) (h' : Tends N M f' c') : Tends N M (fun h g => f h g + f' h g) (c + c') := by
  intro ε hε
  obtain ⟨a, ha, hae⟩ := halves hε
  obtain ⟨b, hb, hbe⟩ := halves ha
  obtain ⟨r, r0, r1⟩ := h b hb
  obtain ⟨s, s0, s1⟩ := h' b hb
  obtain ⟨ρ, p0, p1, p2⟩ := exists_min r0 s0
  refine ⟨ρ, p0, fun h g h1 h2 => ?_⟩
  have u := r1 h g (lt_of_lt_of_le h1 p1) (lt_of_lt_of_le h2 p1)
  have v := s1 h g (lt_of_lt_of_le h1 p2) (lt_of_lt_of_le h2 p2)
  have w := normSq_add_le (f h g + -c) (f' h g + -c')
  rw [show f h g + -c + (f' h g + -c') = f h g + f' h g + -(c + c') by cring] at w
  refine lt_of_le_of_lt w (pos_comb (add_pos (add_pos (sub_pos u) (sub_pos u)) (add_pos (sub_pos v) (sub_pos v))) ?_)
  rw [← hae, ← hbe, show ((2 : Int) : K) = 1 + 1 by cring]; cring

/-- Multiplication by a constant. -/
theorem Tends.scale (h : Tends N M f c) (a : Cx K) : Tends N M (fun h g => a * f h g) (a * c) := by
  intro ε hε
  have hp : 0 < 1 + normSq a := add_pos_of_pos_of_nonneg zero_lt_one (normSq_nonneg a)
  obtain ⟨r, r0, r1⟩ := h ((1 + normSq a)⁻¹ * ε) (mul_pos _ _ (inv_pos hp) hε)
  refine ⟨r, r0, fun h g h1 h2 => ?_⟩
  dsimp only
  rw [show a * f h g + -(a * c) = a * (f h g + -c) by cring, normSq_mul]
  have u := mul_lt_mul_left (r1 h g h1 h2) hp
  rw [← mul_assoc, mul_inv _ (ne_of_gt hp), one_mul] at u
  exact lt_of_le_of_lt (nonneg_comb (normSq_nonneg (f h g + -c)) (by cring)) u

/-- The product of two functions with limit zero. -/
theorem Tends.mul_zero (h : Tends N M f 0) (h' : Tends N M f' 0) : Tends N M (fun h g => f h g * f' h g) 0 := by
  intro ε hε
  obtain ⟨r, r0, r1⟩ := h ε hε
  obtain ⟨s, s0, s1⟩ := h' 1 zero_lt_one
  obtain ⟨ρ, p0, p1, p2⟩ := exists_min r0 s0
  refine ⟨ρ, p0, fun h g h1 h2 => ?_⟩
  have u := r1 h g (lt_of_lt_of_le h1 p1) (lt_of_lt_of_le h2 p1)
  have v := s1 h g (lt_of_lt_of_le h1 p2) (lt_of_lt_of_le h2 p2)
  rw [show ∀ z : Cx K, z + -0 = z from fun z => by cring] at u v ⊢
  rw [normSq_mul]
  have := mul_le_mul_left (le_of_lt v) (normSq_nonneg (f h g))
  rw [mul_one] at this
  exact lt_of_le_of_lt this u

theorem Tends.sub_const (h : Tends N M f c) : Tends N M (fun h g => f h g + -c) 0 :=
  (h.add (Tends.const (-c))).value (add_neg c).symm

theorem Tends.mul (h : Tends N M f c) (h' : Tends N M f' c') : Tends N M (fun h g => f h g * f' h g) (c * c') :=
  (((h.sub_const.mul_zero h'.sub_const).add (h'.scale c)).add (h.sub_const.scale c')).congr (fun _ _ => by cring) |>.value (by cring)

theorem Tends.neg (h : Tends N M f c) : Tends N M (fun h g => -f h g) (-c) :=
  (h.scale (-1)).congr (fun _ _ => by cring) |>.value (by cring)

theorem Tends.conj (h : Tends N M f c) : Tends N M (fun h g => conj (f h g)) (conj c) := by
  intro ε hε
  obtain ⟨r, r0, r1⟩ := h ε hε
  refine ⟨r, r0, fun h g h1 h2 => ?_⟩
  rw [← conj_neg, ← conj_add, normSq_conj]; exact r1 h g h1 h2

theorem Tends.re (h : Tends N M f c) : Tends N M (fun h g => ofReal (f h g).re) (ofReal c.re) := by
  intro ε hε
  obtain ⟨r, r0, r1⟩ := h ε hε
  refine ⟨r, r0, fun h g h1 h2 => lt_of_le_of_lt ?_ (r1 h g h1 h2)⟩
  rw [← ofReal_neg, ← ofReal_add, normSq_ofReal]
  exact nonneg_comb (sq_nonneg (f h g + -c).im) (by unfold normSq; simp only [add_re, neg_re]; cring)

theorem Tends.sum {n : Nat} {f : Nat → (Nat → Cx K) → (Nat → Cx K) → Cx K} {c : Nat → Cx K}
    (h : ∀ i, i < n → Tends N M (f i) (c i)) : Tends N M (fun h g => sum n fun i => f i h g) (sum n c) := by
  induction n with
  | zero => exact Tends.const 0
  | succ n ih => exact (ih fun i hi => h i (by omega)).add (h n (by omega))

/-- Reciprocals of real functions with a nonzero limit. -/
theorem Tends.inv {f : (Nat → Cx K) → (Nat → Cx K) → K} {c : K} (h : Tends N M (fun h g => ofReal (f h g)) (ofReal c)) (hc : c ≠ 0) :
    Tends N M (fun h g => ofReal (f h g)⁻¹) (ofReal c⁻¹) := by
  intro ε hε
  have c2 := sq_pos hc
  obtain ⟨a, ha, hae⟩ := halves c2
  obtain ⟨b, hb, hbe⟩ := halves ha
  obtain ⟨r, r0, r1⟩ := h b hb
  obtain ⟨s, s0, s1⟩ := h (ε * (b * (c * c))) (mul_pos _ _ hε (mul_pos _ _ hb c2))
  obtain ⟨ρ, p0, p1, p2⟩ := exists_min r0 s0
  refine ⟨ρ, p0, fun h g h1 h2 => ?_⟩
  have u := r1 h g (lt_of_lt_of_le h1 p1) (lt_of_lt_of_le h2 p1)
  have v := s1 h g (lt_of_lt_of_le h1 p2) (lt_of_lt_of_le h2 p2)
  dsimp only at u v ⊢
  generalize f h g = z at *
  rw [← ofReal_neg, ← ofReal_add, normSq_ofReal] at u v ⊢
  -- `z² > c²/4 = b`
  have hz2 : b < z * z := by
    have two : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
    have h3 : 0 < ((2 : Int) : K) * (z * z + -b) := by
      have := add_pos_of_pos_of_nonneg (add_pos (sub_pos u) (sub_pos u)) (sq_nonneg (z + z + -c))
      refine lt_of_lt_of_le this (le_of_eq (comb (c := b + b + (b + b)) (d := c * c) ?_ ?_))
      · rw [← hae, ← hbe]
      · rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring
    have h4 := mul_pos _ _ (inv_pos two) h3
    rw [← mul_assoc, inv_mul (ne_of_gt two), one_mul] at h4
    exact pos_comb h4 rfl
  have hz : z ≠ 0 := by
    rintro rfl; rw [zero_mul] at hz2; exact lt_irrefl _ (OrderedField.lt_trans _ _ _ hb hz2)
  have ez := mul_inv z hz
  have ec := mul_inv c hc
  have hw : 0 < (z * z) * (c * c) := mul_pos _ _ (OrderedField.lt_trans _ _ _ hb hz2) c2
  have e1 : (z⁻¹ + -c⁻¹) * (z⁻¹ + -c⁻¹) * ((z * z) * (c * c)) = (z + -c) * (z + -c) := by
    generalize z⁻¹ = zi at *
    generalize c⁻¹ = ci at *
    rw [show (zi + -ci) * (zi + -ci) * (z * z * (c * c)) = ((z * zi) * c + -((c * ci) * z)) * ((z * zi) * c + -((c * ci) * z)) by cring, ez, ec]
    cring
  have h5 : (z⁻¹ + -c⁻¹) * (z⁻¹ + -c⁻¹) * ((z * z) * (c * c)) < ε * ((z * z) * (c * c)) := by
    rw [e1]
    refine lt_of_lt_of_le v (mul_le_mul_left (mul_le_mul_right (le_of_lt hz2) (le_of_lt c2)) (le_of_lt hε))
  have h6 := mul_lt_mul_left h5 (inv_pos hw)
  rwa [mul_comm _ ((_ : K) * (z * z * (c * c))), mul_comm _ (ε * _), mul_assoc, mul_assoc ε, mul_inv _ (ne_of_gt hw), mul_one, mul_one] at h6

/-- Complex reciprocal. -/
def recip (z : Cx K) : Cx K := ofReal (normSq z)⁻¹ * STliFT.Cx.conj z

theorem mul_recip {z : Cx K} (h : z ≠ 0) : z * recip z = 1 := by
  unfold recip
  rw [mul_left_comm, mul_conj, ← ofReal_mul, inv_mul (ne_of_gt (normSq_pos h)), ofReal_one]

theorem Tends.normSq (h : Tends N M f c) : Tends N M (fun h g => ofReal (Cx.normSq (f h g))) (ofReal (Cx.normSq c)) :=
  (h.mul h.conj).congr (fun _ _ => (mul_conj _).symm) |>.value (mul_conj _).symm

theorem Tends.recip (h : Tends N M f c) (hc : c ≠ 0) : Tends N M (fun h g => recip (f h g)) (recip c) :=
  (h.normSq.inv (ne_of_gt (normSq_pos hc))).mul h.conj

theorem Tends.first (x : Nat → Cx K) {i : Nat} (hi : i < N) : Tends N M (fun h _ => x i + h i) (x i) := by
  intro ε hε
  refine ⟨ε, hε, fun h g h1 _ => lt_of_le_of_lt ?_ h1⟩
  rw [show x i + h i + -x i = h i by cring]
  exact le_sum (f := fun i => Cx.normSq (h i)) (fun _ _ => normSq_nonneg _) hi

theorem Tends.second (w : Nat → Cx K) {k : Nat} (hk : k < M) : Tends N M (fun _ g => w k + g k) (w k) := by
  intro ε hε
  refine ⟨ε, hε, fun h g _ h2 => lt_of_le_of_lt ?_ h2⟩
  rw [show w k + g k + -w k = g k by cring]
  exact le_sum (f := fun i => Cx.normSq (g i)) (fun _ _ => normSq_nonneg _) hk

theorem Tends.nonzero (h : Tends N M f c) (hc : c ≠ 0) : ∃ ρ : K, 0 < ρ ∧ ∀ h g, energy N h < ρ → energy M g < ρ → f h g ≠ 0 := by
  obtain ⟨r, r0, r1⟩ := h _ (normSq_pos hc)
  refine ⟨r, r0, fun h g h1 h2 e => ?_⟩
  have := r1 h g h1 h2
  rw [e, zero_add, normSq_neg] at this; exact lt_irrefl _ this

/-- A finite number of conditions that hold near zero hold together near zero. -/
theorem near_all {n : Nat} {p : Nat → (Nat → Cx K) → (Nat → Cx K) → Prop}
    (h : ∀ i, i < n → ∃ ρ : K, 0 < ρ ∧ ∀ h g, energy N h < ρ → energy M g < ρ → p i h g) :
    ∃ ρ : K, 0 < ρ ∧ ∀ h g, energy N h < ρ → energy M g < ρ → ∀ i, i < n → p i h g := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, fun _ _ _ _ i hi => by omega⟩
  | succ n ih =>
    obtain ⟨r, r0, r1⟩ := ih fun i hi => h i (by omega)
    obtain ⟨s, s0, s1⟩ := h n (by omega)
    obtain ⟨ρ, p0, p1, p2⟩ := exists_min r0 s0
    refine ⟨ρ, p0, fun x y h1 h2 i hi => ?_⟩
    by_cases e : i = n
    · subst e; exact s1 x y (lt_of_lt_of_le h1 p2) (lt_of_lt_of_le h2 p2)
    · exact r1 x y (lt_of_lt_of_le h1 p1) (lt_of_lt_of_le h2 p1) i (by omega)
end Tends

/-! ## The frame equations for an arbitrary window -/

theorem frame_general {L T : Nat} (w : Nat → Cx K) {i q j : Nat} (h : At L i q j) (r : Nat) :
    frame (halfShape L T) w r i = if r = q then w (L - j) else if r = q + 1 then w (2 * L - j) else 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold frame halfShape; dsimp only
  by_cases a : r = q
  · subst a
    rw [if_pos rfl, if_pos (by omega), show r * L - i = L - j by omega]
  · by_cases b : r = q + 1
    · subst b
      have : (q + 1) * L = q * L + L := Nat.succ_mul q L
      rw [if_neg a, if_pos rfl, if_pos (by omega), show (q + 1) * L - i = 2 * L - j by omega]
    · rw [if_neg a, if_neg b, if_neg]
      rcases Nat.lt_or_ge r q with c | c
      · have := Nat.mul_le_mul_right L c; rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right L (show q + 2 ≤ r by omega); rw [Nat.add_mul] at this; omega

/-- Product of the weights at `i` and `i + d` in frame `r`. -/
def weight (L T : Nat) (w : Nat → Cx K) (r d i : Nat) : Cx K :=
  frame (halfShape L T) w r i * conj (frame (halfShape L T) w r (i + d))

section
variable {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q) (w : Nat → Cx K)

theorem weight_same {i q j j' d : Nat} (h : At L i q j) (h' : At L (i + d) q j') (r : Nat) :
    weight L T w r d i = if r = q then w (L - j) * conj (w (L - j')) else
      if r = q + 1 then w (2 * L - j) * conj (w (2 * L - j')) else 0 := by
  unfold weight; rw [frame_general w h r, frame_general w h' r]
  by_cases c1 : r = q
  · simp only [if_pos c1]
  · by_cases c2 : r = q + 1
    · simp only [if_neg c1, if_pos c2]
    · simp only [if_neg c1, if_neg c2, zero_mul]

theorem weight_cross {i q j j' d : Nat} (h : At L i q j) (h' : At L (i + d) (q + 1) j') (r : Nat) :
    weight L T w r d i = if r = q + 1 then w (2 * L - j) * conj (w (L - j')) else 0 := by
  unfold weight; rw [frame_general w h r, frame_general w h' r]
  by_cases c1 : r = q
  · simp only [if_neg (by omega : ¬ r = q + 1), if_neg (by omega : ¬ r = q + 1 + 1), conj_zero, mul_zero]
  · by_cases c2 : r = q + 1
    · simp only [if_neg c1, if_pos c2]
    · simp only [if_neg c1, if_neg c2, zero_mul]

include A in
/-- Lags that do not occur in the first and last frames. -/
theorem autocorr_support (E : Nat → Nat → Cx K) (r d : Nat) (h1 : 1 ≤ d)
    (hr : r = 0 ∨ (r = 1 ∧ L < d) ∨ (r = T + 1 ∧ L ≤ d)) : autocorr (halfShape L T) w E r d = 0 := by
  apply sum_eq_zero; intro i hi
  have hi : i < T * L + 1 - d := hi
  have a := at_self A.hop i
  have a' := at_self A.hop (i + d)
  have b' := a'.block_le (T := T) (by omega)
  have m := a.mono a' (by omega)
  rw [frame_general w a r, frame_general w a' r]
  obtain ⟨u1, u2, u3⟩ := a
  obtain ⟨v1, v2, v3⟩ := a'
  generalize blk L i = q at *
  generalize blk L (i + d) = q' at *
  by_cases c : (r = q ∨ r = q + 1) ∧ (r = q' ∨ r = q' + 1)
  · exfalso
    rcases hr with rfl | ⟨rfl, hd⟩ | ⟨rfl, hd⟩
    · have e1 : q = 0 := by omega
      have e2 : q' = 0 := by omega
      subst e1; subst e2; omega
    · have e1 : q = 0 ∨ q = 1 := by omega
      have e2 : q' = 0 ∨ q' = 1 := by omega
      rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;> omega
    · have e1 : q = T := by omega
      have e2 : q' = T := by omega
      subst e1; subst e2; omega
  · by_cases c1 : r = q ∨ r = q + 1
    · have c2 : ¬ (r = q' ∨ r = q' + 1) := fun h => c ⟨c1, h⟩
      rw [if_neg (fun h => c2 (Or.inl h)), if_neg (fun h => c2 (Or.inr h)), conj_zero, mul_zero, zero_mul]
    · rw [if_neg (fun h => c1 (Or.inl h)), if_neg (fun h => c1 (Or.inr h)), zero_mul, zero_mul]

/-! ### Lag zero -/

/-- Change of the entry `(0, 0)`. -/
def first (w : Nat → Cx K) (h : Nat → K) : K := (normSq (w 0))⁻¹ * h 0
/-- Residual at lag zero after the change of the entry `(0, 0)`. -/
def rest (L : Nat) (w : Nat → Cx K) (h : Nat → K) (r : Nat) : K := h r + -(if r = 1 then normSq (w L) * first w h else 0)
/-- Forward substitution for the entries at `P`. -/
def forwardG (L P : Nat) (w : Nat → Cx K) (h : Nat → K) : Nat → K
  | 0 => 0
  | r + 1 => (normSq (w (L - P)))⁻¹ * (rest L w h (r + 1) + -(normSq (w (2 * L - P)) * forwardG L P w h r))
/-- Determinant of the last two equations. -/
def detG (L P Q : Nat) (w : Nat → Cx K) : K :=
  normSq (w (L - P)) * normSq (w (2 * L - Q)) + -(normSq (w (2 * L - P)) * normSq (w (L - Q)))
def rhsG (L T P : Nat) (w : Nat → Cx K) (h : Nat → K) : K := rest L w h T + -(normSq (w (2 * L - P)) * forwardG L P w h (T - 1))
def lastG (L T P Q : Nat) (w : Nat → Cx K) (h : Nat → K) : K :=
  (detG L P Q w)⁻¹ * (normSq (w (L - P)) * h (T + 1) + -(normSq (w (2 * L - P)) * rhsG L T P w h))
def diagG (L T P Q : Nat) (w : Nat → Cx K) (h : Nat → K) (r : Nat) : K :=
  if r = T then (detG L P Q w)⁻¹ * (normSq (w (2 * L - Q)) * rhsG L T P w h + -(normSq (w (L - Q)) * h (T + 1)))
  else forwardG L P w h r

theorem diagG_equations (hT : 2 ≤ T) (h : Nat → K) (h0 : normSq (w 0) ≠ 0) (hP : normSq (w (L - P)) ≠ 0) (hD : detG L P Q w ≠ 0) :
    normSq (w 0) * first w h = h 0 ∧
    (∀ r, r < T → normSq (w (L - P)) * diagG L T P Q w h (r + 1) + normSq (w (2 * L - P)) * (if r = 0 then 0 else diagG L T P Q w h r) +
      (if r + 1 = T then normSq (w (L - Q)) * lastG L T P Q w h else 0) + (if r = 0 then normSq (w L) * first w h else 0) = h (r + 1)) ∧
    normSq (w (2 * L - P)) * diagG L T P Q w h T + normSq (w (2 * L - Q)) * lastG L T P Q w h = h (T + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold first; rw [← mul_assoc, mul_inv _ h0, one_mul]
  · intro r hr
    have e : (if r = 0 then 0 else diagG L T P Q w h r) = forwardG L P w h r := by
      by_cases h0 : r = 0
      · subst h0; rfl
      · rw [if_neg h0]; unfold diagG; rw [if_neg (by omega)]
    have e2 : rest L w h (r + 1) + (if r = 0 then normSq (w L) * first w h else 0) = h (r + 1) := by
      unfold rest
      by_cases h0 : r = 0
      · subst h0; rw [if_pos rfl, if_pos rfl]; cring
      · rw [if_neg h0, if_neg (by omega)]; cring
    rw [e, ← e2]
    unfold diagG
    by_cases h1 : r + 1 = T
    · subst h1
      rw [if_pos rfl, if_pos rfl]
      have e3 : rest L w h (r + 1) = rhsG L (r + 1) P w h + normSq (w (2 * L - P)) * forwardG L P w h r := by
        unfold rhsG; rw [Nat.add_sub_cancel]; cring
      rw [e3]
      have hd := mul_inv _ hD
      unfold lastG
      generalize (detG L P Q w)⁻¹ = di at *
      unfold detG at hd
      exact comb_mul (rhsG L (r + 1) P w h) hd (by cring)
    · rw [if_neg h1, if_neg h1]; simp only [forwardG]
      exact comb_mul (rest L w h (r + 1) + -(normSq (w (2 * L - P)) * forwardG L P w h r)) (mul_inv _ hP) (by cring)
  · unfold diagG lastG; rw [if_pos rfl]
    have hd := mul_inv _ hD
    generalize (detG L P Q w)⁻¹ = di at *
    unfold detG at hd
    exact comb_mul (h (T + 1)) hd (by cring)

/-! ### Positive lags. `R r d` are the residuals. -/

noncomputable def alphaG (L : Nat) (S : Nat → Bool) (w : Nat → Cx K) (R : Nat → Nat → Cx K) (d : Nat) : Cx K :=
  recip (w (L - short S d) * conj (w (L - (short S d + d)))) * R 1 d
noncomputable def betaG (L T : Nat) (S : Nat → Bool) (w : Nat → Cx K) (R : Nat → Nat → Cx K) (d : Nat) : Cx K :=
  recip (w (2 * L - short S d) * conj (w (2 * L - (short S d + d)))) * R (T + 1) d
noncomputable def spillG (L T : Nat) (S : Nat → Bool) (w : Nat → Cx K) (R : Nat → Nat → Cx K) (r d : Nat) : Cx K :=
  if d < L then (if r = 2 then w (2 * L - short S d) * conj (w (2 * L - (short S d + d))) * alphaG L S w R d else 0) +
    (if r = T then w (L - short S d) * conj (w (L - (short S d + d))) * betaG L T S w R d else 0) else 0
noncomputable def gammaG (L T : Nat) (S : Nat → Bool) (w : Nat → Cx K) (R : Nat → Nat → Cx K) (r d : Nat) : Cx K :=
  recip (w (2 * L - cross L S d) * conj (w (L - (cross L S d + d - L)))) * (R r d + -spillG L T S w R r d)
/-- Change of the entry `(0, L)`. -/
def cornerG (L : Nat) (w : Nat → Cx K) (R : Nat → Nat → Cx K) : Cx K := recip (w L * conj (w 0)) * R 1 L

def corrDiagG (L T P Q : Nat) (w : Nat → Cx K) (h : Nat → K) (i : Nat) : Cx K :=
  pt 0 (ofReal (first w h)) i + ((sum T fun q => pt (idx L (q + 1) P) (ofReal (diagG L T P Q w h (q + 1))) i) +
    pt (idx L T Q) (ofReal (lastG L T P Q w h)) i)
noncomputable def corrLagG (L T : Nat) (S : Nat → Bool) (w : Nat → Cx K) (R : Nat → Nat → Cx K) (d i : Nat) : Cx K :=
  if d < 2 * L then
    (if d < L then pt (idx L 1 (short S d)) (alphaG L S w R d) i + pt (idx L T (short S d)) (betaG L T S w R d) i else 0) +
      ((if d = L then pt 0 (cornerG L w R) i else 0) +
      sum (T - 1) fun q => pt (idx L (q + 1) (cross L S d)) (gammaG L T S w R (q + 2) d) i)
  else 0
/-- The correction for the residuals `R`. -/
noncomputable def corrG (L T : Nat) (S : Nat → Bool) (P Q : Nat) (w : Nat → Cx K) (R : Nat → Nat → Cx K) (i j : Nat) : Cx K :=
  if i = j then corrDiagG L T P Q w (fun r => (R r 0).re) i
  else if i < j then corrLagG L T S w R (j - i) i else conj (corrLagG L T S w R (i - j) j)

theorem corrG_hermitian (N : Nat) (R : Nat → Nat → Cx K) : Hermitian N (corrG L T S P Q w R) := by
  intro i j _ _
  unfold corrG
  by_cases h : i = j
  · subst h
    rw [if_pos rfl]; unfold corrDiagG
    rw [conj_add, conj_add, sum_conj, pt_conj, pt_conj]; congr 2
    exact sum_congr fun q _ => (pt_conj _ _ _).symm
  · rw [if_neg h, if_neg (Ne.symm h)]
    by_cases h1 : i < j
    · rw [if_pos h1, if_neg (by omega), conj_conj]
    · rw [if_neg h1, if_pos (by omega)]

include A in
theorem corrG_lag (hw : ∀ k, k < 2 * L → w k ≠ 0) (R : Nat → Nat → Cx K)
    (hR : ∀ r d, 1 ≤ d → (r = 0 ∨ (r = 1 ∧ L < d) ∨ (r = T + 1 ∧ L ≤ d)) → R r d = 0)
    (r d : Nat) (hr : r < T + 2) (h1 : 1 ≤ d) (h2 : d < 2 * L) :
    autocorr (halfShape L T) w (corrG L T S P Q w R) r d = R r d := by
  have hT := A.blocks
  have hL := A.hop
  have cancel : ∀ i j, i < 2 * L → j < 2 * L → ∀ z : Cx K, w i * conj (w j) * (recip (w i * conj (w j)) * z) = z := fun i j hi hj z => by
    rw [← mul_assoc, mul_recip, one_mul]
    refine Cx.mul_ne_zero (hw i hi) fun e => hw j hj ?_
    rw [← conj_conj (w j), e, conj_zero]
  have e0 : autocorr (halfShape L T) w (corrG L T S P Q w R) r d =
      sum (T * L + 1 - d) fun i => weight L T w r d i * corrLagG L T S w R d i := by
    apply sum_congr; intro i _
    unfold corrG weight
    rw [if_neg (by omega), if_pos (by omega), show i + d - i = d by omega]
  have e1 : (sum (T * L + 1 - d) fun i => weight L T w r d i *
      (if d < L then pt (idx L 1 (short S d)) (alphaG L S w R d) i + pt (idx L T (short S d)) (betaG L T S w R d) i else 0)) =
      if d < L then (if r = 1 then w (L - short S d) * conj (w (L - (short S d + d))) else
          if r = 2 then w (2 * L - short S d) * conj (w (2 * L - (short S d + d))) else 0) * alphaG L S w R d +
        (if r = T then w (L - short S d) * conj (w (L - (short S d + d))) else
          if r = T + 1 then w (2 * L - short S d) * conj (w (2 * L - (short S d + d))) else 0) * betaG L T S w R d else 0 := by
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
        weight_same w (at1 1 (by omega)) (at2 1 (by omega)), weight_same w (at1 T (by omega)) (at2 T (by omega))]
    · simp only [if_neg h, mul_zero]; exact sum_eq_zero fun _ _ => rfl
  have e3 : (sum (T * L + 1 - d) fun i => weight L T w r d i * (if d = L then pt 0 (cornerG L w R) i else 0)) =
      if d = L ∧ r = 1 then R 1 L else 0 := by
    by_cases h : d = L
    · subst h
      simp only [if_true, true_and]
      have hTL := Nat.mul_le_mul_right d (show 1 ≤ T by omega)
      have z := at_zero A
      rw [sum_pt (by omega), weight_cross w z (q := 0) (j' := d) (by unfold At; omega)]
      by_cases c : r = 1
      · rw [if_pos c, if_pos c, Nat.sub_self, show 2 * d - d = d by omega]
        unfold cornerG; exact cancel d 0 (by omega) (by omega) _
      · rw [if_neg c, if_neg c, zero_mul]
    · simp only [if_neg h, mul_zero]
      rw [if_neg (fun h3 => h h3.1)]; exact sum_eq_zero fun _ _ => rfl
  have e2 : (sum (T * L + 1 - d) fun i => weight L T w r d i *
      sum (T - 1) fun q => pt (idx L (q + 1) (cross L S d)) (gammaG L T S w R (q + 2) d) i) =
      if 2 ≤ r ∧ r ≤ T then R r d + -spillG L T S w R r d else 0 := by
    obtain ⟨s1, j, s2, s3⟩ := cross_spec A h1 h2
    have b1 := A.sub _ s1
    have b2 := A.sub _ s2
    have at1 := fun q => at_idx (L := L) (q := q + 1) (by omega) b1.1 b1.2
    have at2 : ∀ q, At L (idx L (q + 1) (cross L S d) + d) (q + 1 + 1) j := fun q => by
      have := (at1 q).1; have e : (q + 1 + 1) * L = (q + 1) * L + L := Nat.succ_mul _ _; exact ⟨by omega, b2⟩
    rw [sum_congr fun i _ => (sum_mul_left _ _ _).symm, sum_comm]
    rw [sum_congr (g := fun q => if q = r - 2 then (if 2 ≤ r then R r d + -spillG L T S w R r d else 0) else 0) fun q hq => by
      have lt : idx L (q + 1) (cross L S d) < T * L + 1 - d := by
        have := (at2 q).1; have := Nat.mul_le_mul_right L (show q + 1 + 1 ≤ T by omega); omega
      rw [sum_pt lt, weight_cross w (at1 q) (at2 q)]
      dsimp only
      by_cases c : r = q + 1 + 1
      · subst c; rw [if_pos rfl, if_pos (by omega), if_pos (by omega)]
        unfold gammaG
        rw [show cross L S d + d - L = j by omega]
        exact cancel _ _ (by omega) (by omega) _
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
  unfold corrLagG
  simp only [if_pos h2, mul_add]
  rw [sum_add, sum_add, e1, e2, e3]
  by_cases hin : 2 ≤ r ∧ r ≤ T
  · rw [if_pos hin, if_neg (by omega : ¬ (d = L ∧ r = 1))]
    unfold spillG
    by_cases h : d < L
    · rw [if_pos h, if_pos h, if_neg (by omega : ¬ r = 1), if_neg (by omega : ¬ r = T + 1)]
      split <;> split <;> cring
    · rw [if_neg h, if_neg h]; cring
  · rw [if_neg hin, add_zero]
    by_cases h : d < L
    · obtain ⟨s1, s2⟩ := short_spec A h
      have b1 := A.sub _ s1
      have b2 := A.sub _ s2
      rw [if_pos h, if_neg (by omega : ¬ (d = L ∧ r = 1)), add_zero]
      by_cases c0 : r = 0
      · rw [hR r d h1 (Or.inl c0), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]; cring
      · by_cases c1 : r = 1
        · subst c1
          rw [if_pos rfl, if_neg (by omega), if_neg (by omega)]
          unfold alphaG; rw [cancel _ _ (by omega) (by omega)]; cring
        · have c2 : r = T + 1 := by omega
          subst c2
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
          unfold betaG; rw [cancel _ _ (by omega) (by omega)]; cring
    · rw [if_neg h, zero_add]
      by_cases c : d = L ∧ r = 1
      · rw [if_pos c, c.1, c.2]
      · rw [if_neg c]; exact (hR r d h1 (by omega)).symm

include A in
theorem corrG_zero (hw : ∀ k, k < 2 * L → w k ≠ 0) (hD : detG L P Q w ≠ 0) (R : Nat → Nat → Cx K)
    (hR : ∀ r, R r 0 = ofReal (R r 0).re) (r : Nat) (hr : r < T + 2) :
    autocorr (halfShape L T) w (corrG L T S P Q w R) r 0 = R r 0 := by
  have hT := A.blocks
  have hL := A.hop
  have pr := A.P_range
  have qr := A.Q_range
  have ne : ∀ k, k < 2 * L → normSq (w k) ≠ 0 := fun k hk => ne_of_gt (normSq_pos (hw k hk))
  have e0 : autocorr (halfShape L T) w (corrG L T S P Q w R) r 0 =
      sum (T * L + 1) fun i => weight L T w r 0 i * corrDiagG L T P Q w (fun r => (R r 0).re) i := by
    apply sum_congr; intro i _
    unfold corrG weight
    rw [if_pos (by omega)]
  rw [e0, hR r]
  show _ = ofReal ((fun r => (R r 0).re) r)
  unfold corrDiagG
  generalize (fun r => (R r 0).re) = h at *
  simp only [mul_add]
  have atP := fun q => at_idx (L := L) (q := q + 1) (by omega) pr.1 pr.2
  have atQ := at_idx (L := L) (q := T) (by omega) qr.1 qr.2
  rw [sum_add, sum_add, sum_pt (by omega), sum_pt (idx_lt (by omega) (by omega) qr.1 qr.2), weight_same w (d := 0) atQ atQ,
    weight_same w (d := 0) (at_zero A) (at_zero A), sum_congr fun i _ => (sum_mul_left _ _ _).symm, sum_comm]
  simp only [mul_conj]
  rw [sum_congr (g := fun q => (if q = r - 1 then (if 1 ≤ r then ofReal (normSq (w (L - P)) * diagG L T P Q w h r) else 0) else 0) +
      (if q = r - 2 then (if 2 ≤ r then ofReal (normSq (w (2 * L - P)) * diagG L T P Q w h (r - 1)) else 0) else 0)) fun q hq => by
    rw [sum_pt (idx_lt (by omega) (by omega) pr.1 pr.2), weight_same w (d := 0) (atP q) (atP q)]
    simp only [mul_conj]
    by_cases c : r = q + 1
    · subst c
      rw [if_pos rfl, if_pos (by omega), if_pos (by omega), ofReal_mul]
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
  rw [sum_add, sum_if, sum_if, Nat.sub_self, show 2 * L - L = L by omega]
  obtain ⟨q0, q1, q2⟩ := diagG_equations (L := L) (T := T) (P := P) (Q := Q) w (by omega) h (ne 0 (by omega)) (ne (L - P) (by omega)) hD
  cases r with
  | zero =>
    simp only [if_neg (by omega : ¬ 1 ≤ 0), if_neg (by omega : ¬ 2 ≤ 0), if_neg (by omega : ¬ 0 = T), if_neg (by omega : ¬ 0 = T + 1), ite_self, if_true]
    rw [← q0, ofReal_mul]; cring
  | succ r =>
    rw [if_neg (by omega : ¬ r + 1 = 0)]
    by_cases c : r < T
    · rw [← q1 r c, if_pos (by omega : r + 1 - 1 < T), if_pos (by omega : 1 ≤ r + 1), if_pos (by omega : r + 1 - 2 < T), if_neg (by omega : ¬ r + 1 = T + 1)]
      by_cases c0 : r = 0
      · subst c0
        rw [if_neg (by omega : ¬ 2 ≤ 0 + 1), if_neg (by omega : ¬ 0 + 1 = T), if_pos rfl, if_pos rfl, if_neg (by omega : ¬ 0 + 1 = T), if_pos rfl]
        simp only [ofReal_add, ofReal_mul, ofReal_zero]; cring
      · rw [if_pos (by omega : 2 ≤ r + 1), if_neg c0, if_neg c0, if_neg (by omega : ¬ r + 1 = 0 + 1), show r + 1 - 1 = r by omega]
        by_cases c1 : r + 1 = T
        · rw [if_pos c1, if_pos c1]; simp only [ofReal_add, ofReal_mul, ofReal_zero]; cring
        · rw [if_neg c1, if_neg c1]; simp only [ofReal_add, ofReal_mul, ofReal_zero]; cring
    · have c1 : r = T := by omega
      subst c1
      rw [← q2, if_neg (by omega : ¬ r + 1 = 0 + 1), if_neg (by omega : ¬ r + 1 - 1 < r), if_pos (by omega : r + 1 - 2 < r), if_pos (by omega : 2 ≤ r + 1),
        if_neg (by omega : ¬ r + 1 = r), if_pos rfl, show r + 1 - 1 = r by omega]
      simp only [ofReal_add, ofReal_mul]; cring

end
end STliFT
