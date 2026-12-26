import STliFT.Family
/-!
# Section 6, first part: probability laws on signals and failure at fixed size

`Law K N` is a probability measure on a σ-algebra of sets of signals that contains the open sets of
`C^N`. Over the real numbers every Borel probability measure on `C^N` gives one.
-/
namespace STliFT
open CRing Cx OrderedField

/-- A set of signals (a predicate) that is open for `‖h‖² = Σ_{i < N} |h i|²`. -/
def IsOpen {K : Type} [OrderedField K] (N : Nat) (U : (Nat → Cx K) → Prop) : Prop :=
  ∀ x, U x → ∃ ρ : K, 0 < ρ ∧ ∀ h, energy N h < ρ → U fun i => x i + h i

/-- A probability measure on a σ-algebra containing the open sets. -/
structure Law (K : Type) [OrderedField K] (N : Nat) where
  Event : ((Nat → Cx K) → Prop) → Prop
  prob : ((Nat → Cx K) → Prop) → K
  open_event : ∀ U, IsOpen N U → Event U
  compl_event : ∀ A, Event A → Event fun x => ¬ A x
  union_event : ∀ A : Nat → (Nat → Cx K) → Prop, (∀ n, Event (A n)) → Event fun x => ∃ n, A n x
  nonneg : ∀ A, Event A → 0 ≤ prob A
  total : prob (fun _ => True) = 1
  additive : ∀ A B, Event A → Event B → (∀ x, ¬ (A x ∧ B x)) → prob (fun x => A x ∨ B x) = prob A + prob B
  /-- Continuity along increasing sequences, equivalent to countable additivity. -/
  increasing : ∀ A : Nat → (Nat → Cx K) → Prop, (∀ n, Event (A n)) → (∀ n x, A n x → A (n + 1) x) →
    ∀ η : K, 0 < η → ∃ n, prob (fun x => ∃ n, A n x) < prob (A n) + η

variable {K : Type} [OrderedField K]

namespace Law
variable {N : Nat} (μ : Law K N)

theorem union2 {A B : (Nat → Cx K) → Prop} (hA : μ.Event A) (hB : μ.Event B) : μ.Event fun x => A x ∨ B x := by
  have := μ.union_event (fun n => if n = 0 then A else B) (fun n => by dsimp only; split <;> assumption)
  have e : (fun x => ∃ n : Nat, (if n = 0 then A else B) x) = fun x => A x ∨ B x := by
    funext x; apply propext; constructor
    · rintro ⟨n, h⟩
      by_cases h0 : n = 0
      · rw [if_pos h0] at h; exact Or.inl h
      · rw [if_neg h0] at h; exact Or.inr h
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  exact e ▸ this

theorem inter2 {A B : (Nat → Cx K) → Prop} (hA : μ.Event A) (hB : μ.Event B) : μ.Event fun x => A x ∧ B x := by
  have := μ.compl_event _ (μ.union2 (μ.compl_event _ hA) (μ.compl_event _ hB))
  have e : (fun x => ¬ (¬ A x ∨ ¬ B x)) = fun x => A x ∧ B x := by
    funext x; apply propext; constructor
    · intro h; exact ⟨Classical.byContradiction fun h1 => h (Or.inl h1), Classical.byContradiction fun h1 => h (Or.inr h1)⟩
    · rintro ⟨h1, h2⟩ (h | h)
      · exact h h1
      · exact h h2
  exact e ▸ this

/-- `prob A = prob (A ∧ B) + prob (A ∧ ¬ B)`. -/
theorem split {A B : (Nat → Cx K) → Prop} (hA : μ.Event A) (hB : μ.Event B) :
    μ.prob A = μ.prob (fun x => A x ∧ B x) + μ.prob (fun x => A x ∧ ¬ B x) := by
  rw [← μ.additive _ _ (μ.inter2 hA hB) (μ.inter2 hA (μ.compl_event _ hB)) fun x h => h.2.2 h.1.2]
  congr 1; funext x; apply propext; constructor
  · intro h
    by_cases h1 : B x
    · exact Or.inl ⟨h, h1⟩
    · exact Or.inr ⟨h, h1⟩
  · rintro (h | h) <;> exact h.1

theorem mono {A B : (Nat → Cx K) → Prop} (hA : μ.Event A) (hB : μ.Event B) (h : ∀ x, A x → B x) :
    μ.prob A ≤ μ.prob B := by
  rw [μ.split hB hA, show (fun x => B x ∧ A x) = A from funext fun x => propext ⟨fun h1 => h1.2, fun h1 => ⟨h x h1, h1⟩⟩]
  exact nonneg_comb (μ.nonneg _ (μ.inter2 hB (μ.compl_event _ hA))) (by cring)

theorem true_event : μ.Event fun _ => True := μ.open_event _ fun _ _ => ⟨1, zero_lt_one, fun _ _ => trivial⟩

theorem empty {A : (Nat → Cx K) → Prop} (h : ∀ x, ¬ A x) : μ.prob A = 0 := by
  have e : A = fun _ => False := funext fun x => propext ⟨h x, False.elim⟩
  have hA : μ.Event fun _ : Nat → Cx K => False := by
    have := μ.compl_event _ μ.true_event
    rwa [show (fun x : Nat → Cx K => ¬ True) = fun _ => False from funext fun _ => propext ⟨fun h => h trivial, False.elim⟩] at this
  have := μ.additive _ _ hA hA fun x h => h.1
  rw [show (fun x : Nat → Cx K => False ∨ False) = fun _ => False from funext fun _ => propext ⟨fun h => h.elim id id, Or.inl⟩] at this
  rw [e]; exact comb_mul (-1) this (by cring)

theorem le_one {A : (Nat → Cx K) → Prop} (hA : μ.Event A) : μ.prob A ≤ 1 := by
  rw [← μ.total]; exact μ.mono hA μ.true_event fun _ _ => trivial

/-- If every point of a set of probability one lies in all but finitely many `A n`, then `prob (A n) → 1`. -/
theorem eventually {G : (Nat → Cx K) → Prop} (hG : μ.Event G) (h1 : μ.prob G = 1) (A : Nat → (Nat → Cx K) → Prop)
    (hA : ∀ n, μ.Event (A n)) (h : ∀ x, G x → ∃ n0, ∀ n, n0 ≤ n → A n x) {η : K} (hη : 0 < η) :
    ∃ n0, ∀ n, n0 ≤ n → 1 < μ.prob (A n) + η := by
  let B : Nat → (Nat → Cx K) → Prop := fun k x => ∀ n, k ≤ n → A n x
  have hB : ∀ k, μ.Event (B k) := by
    intro k
    have h2 : ∀ n, μ.Event fun x => ¬ (k ≤ n → A n x) := by
      intro n
      apply μ.compl_event
      by_cases hk : k ≤ n
      · rw [show (fun x => k ≤ n → A n x) = A n from funext fun x => propext ⟨fun h => h hk, fun h _ => h⟩]; exact hA n
      · rw [show (fun x => k ≤ n → A n x) = fun _ => True from funext fun x => propext ⟨fun _ => trivial, fun _ h => absurd h hk⟩]
        exact μ.true_event
    have h3 := μ.compl_event _ (μ.union_event _ h2)
    rwa [show (fun x => ¬ ∃ n, ¬ (k ≤ n → A n x)) = B k from funext fun x => propext
      ⟨fun h n => Classical.byContradiction fun h4 => h ⟨n, h4⟩, fun h ⟨n, h4⟩ => h4 (h n)⟩] at h3
  obtain ⟨k, hk⟩ := μ.increasing B hB (fun k x h n hn => h n (by omega)) η hη
  have h2 := μ.mono hG (μ.union_event _ hB) h
  rw [h1] at h2
  refine ⟨k, fun n hn => lt_of_le_of_lt h2 (lt_of_lt_of_le hk ?_)⟩
  exact add_le_add (μ.mono (hB k) (hA n) fun x hx => hx n hn) (le_refl _)

end Law

/-! ## Continuity of partial energies -/

/-- Continuity of a real function of the signal. -/
def IsContinuous (N : Nat) (c : (Nat → Cx K) → K) : Prop :=
  ∀ x (ε : K), 0 < ε → ∃ ρ : K, 0 < ρ ∧ ∀ h, energy N h < ρ →
    c x < c (fun i => x i + h i) + ε ∧ c (fun i => x i + h i) < c x + ε

theorem halves {ε : K} (hε : 0 < ε) : ∃ a : K, 0 < a ∧ a + a = ε := by
  have two : (0 : K) < ((2 : Int) : K) := cast_pos (by decide)
  refine ⟨((2 : Int) : K)⁻¹ * ε, mul_pos _ _ (inv_pos two) hε, ?_⟩
  exact comb_mul ε (inv_mul (ne_of_gt two)) (by rw [show ((2 : Int) : K) = 1 + 1 by cring]; cring)

theorem partEnergy_continuous (N : Nat) (p : Nat → Bool) : IsContinuous (K := K) N (partEnergy N p) := by
  intro x ε hε
  obtain ⟨a, ha, hae⟩ := halves hε
  obtain ⟨l, l0, _, _, l1⟩ := exists_small ha (energy_nonneg N x)
  have li := inv_pos l0
  obtain ⟨ρ, r0, _, _, r1⟩ := exists_small ha (M := 1 + l⁻¹) (le_of_lt (add_pos zero_lt_one li))
  refine ⟨ρ, r0, fun h hh => ?_⟩
  have e := inv_mul (ne_of_gt l0)
  have up : partEnergy N p (fun i => x i + h i) ≤ partEnergy N p x + (l * energy N x + (1 + l⁻¹) * energy N h) := by
    unfold partEnergy energy
    rw [← sum_mul_left, ← sum_mul_left, ← sum_add, ← sum_add]
    apply sum_le_sum; intro i _
    split
    · refine nonneg_comb (mul_nonneg (le_of_lt li) (normSq_nonneg (ofReal l * x i + -h i))) ?_
      unfold normSq
      simp only [mul_re, mul_im, add_re, add_im, neg_re, neg_im, ofReal_re, ofReal_im]
      exact comb_mul (-(l * ((x i).re * (x i).re + (x i).im * (x i).im) + -(((2 : Int) : K) * ((x i).re * (h i).re + (x i).im * (h i).im)))) e (by cring)
    · rw [zero_add]
      exact add_nonneg (mul_nonneg (le_of_lt l0) (normSq_nonneg _)) (mul_nonneg (le_of_lt (add_pos zero_lt_one li)) (normSq_nonneg _))
  have down : partEnergy N p x ≤ partEnergy N p (fun i => x i + h i) + (l * energy N x + (1 + l⁻¹) * energy N h) := by
    unfold partEnergy energy
    rw [← sum_mul_left, ← sum_mul_left, ← sum_add, ← sum_add]
    apply sum_le_sum; intro i _
    split
    · refine nonneg_comb (add_nonneg (mul_nonneg (le_of_lt li) (normSq_nonneg (ofReal l * x i + h i))) (add_nonneg (normSq_nonneg (h i)) (normSq_nonneg (h i)))) ?_
      unfold normSq
      simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im]
      exact comb_mul (-(l * ((x i).re * (x i).re + (x i).im * (x i).im) + (((2 : Int) : K) * ((x i).re * (h i).re + (x i).im * (h i).im)))) e (by cring)
    · rw [zero_add]
      exact add_nonneg (mul_nonneg (le_of_lt l0) (normSq_nonneg _)) (mul_nonneg (le_of_lt (add_pos zero_lt_one li)) (normSq_nonneg _))
  have small : l * energy N x + (1 + l⁻¹) * energy N h < ε := by
    rw [← hae]
    refine add_lt_add l1 (lt_of_le_of_lt ?_ r1)
    rw [mul_comm ρ]
    exact mul_le_mul_left (le_of_lt hh) (le_of_lt (add_pos zero_lt_one li))
  exact ⟨lt_of_le_of_lt down (add_lt_add_left _ _ _ small), lt_of_le_of_lt up (add_lt_add_left _ _ _ small)⟩

theorem energy_eq_part (N : Nat) (x : Nat → Cx K) : energy N x = partEnergy N (fun _ => true) x :=
  sum_congr fun _ _ => rfl

theorem energy_continuous (N : Nat) : IsContinuous (K := K) N (energy N) := by
  rw [show (energy N : (Nat → Cx K) → K) = partEnergy N fun _ => true from funext (energy_eq_part N)]
  exact partEnergy_continuous N _

theorem IsContinuous.add {N : Nat} {c d : (Nat → Cx K) → K} (hc : IsContinuous N c) (hd : IsContinuous N d) :
    IsContinuous N fun x => c x + d x := by
  intro x ε hε
  obtain ⟨a, ha, hae⟩ := halves hε
  obtain ⟨r, r0, r1⟩ := hc x a ha
  obtain ⟨s, s0, s1⟩ := hd x a ha
  obtain ⟨ρ, h0, h1, h2⟩ := exists_min r0 s0
  refine ⟨ρ, h0, fun h hh => ?_⟩
  obtain ⟨u1, u2⟩ := r1 h (lt_of_lt_of_le hh h1)
  obtain ⟨v1, v2⟩ := s1 h (lt_of_lt_of_le hh h2)
  rw [← hae]
  exact ⟨pos_comb (add_pos (sub_pos u1) (sub_pos v1)) (by cring), pos_comb (add_pos (sub_pos u2) (sub_pos v2)) (by cring)⟩

theorem IsContinuous.scale {N : Nat} {c : (Nat → Cx K) → K} (hc : IsContinuous N c) {a : K} (ha : 0 < a) :
    IsContinuous N fun x => a * c x := by
  intro x ε hε
  have e := mul_inv a (ne_of_gt ha)
  obtain ⟨r, r0, r1⟩ := hc x (a⁻¹ * ε) (mul_pos _ _ (inv_pos ha) hε)
  refine ⟨r, r0, fun h hh => ?_⟩
  obtain ⟨u1, u2⟩ := r1 h hh
  exact ⟨pos_comb (mul_pos _ _ ha (sub_pos u1)) (comb_mul (-ε) e (by cring)),
    pos_comb (mul_pos _ _ ha (sub_pos u2)) (comb_mul (-ε) e (by cring))⟩

theorem nonvanishing_open (N : Nat) : IsOpen (K := K) N (Nonvanishing N) := by
  intro x hx
  obtain ⟨m, m0, _, hm⟩ := exists_lower hx
  refine ⟨m, m0, fun h hh i hi e => ?_⟩
  have e2 : h i = -x i := comb e (by cring)
  have h1 : normSq (h i) ≤ energy N h := le_sum (f := fun i => normSq (h i)) (fun _ _ => normSq_nonneg _) hi
  rw [e2, normSq_neg] at h1
  exact lt_irrefl _ (lt_of_le_of_lt (le_trans (hm i hi) h1) hh)

theorem less_open {N : Nat} {c d : (Nat → Cx K) → K} (hc : IsContinuous N c) (hd : IsContinuous N d) :
    IsOpen N fun x => c x < d x := by
  intro x hx
  obtain ⟨a, ha, hae⟩ := halves (sub_pos hx)
  obtain ⟨r, r0, r1⟩ := hc x a ha
  obtain ⟨s, s0, s1⟩ := hd x a ha
  obtain ⟨ρ, h0, h1, h2⟩ := exists_min r0 s0
  refine ⟨ρ, h0, fun h hh => ?_⟩
  exact pos_comb (add_pos (sub_pos (r1 h (lt_of_lt_of_le hh h1)).2) (sub_pos (s1 h (lt_of_lt_of_le hh h2)).1))
    (comb hae.symm (by cring))

/-! ## Failure events -/

/-- The data of `x` have a positive definite matrix of trace below `c`. Positive definiteness is
stated with a margin, `v* Y v ≥ ν ‖v‖²` for some `ν > 0`. Over the real numbers this is
the same as `v* Y v > 0` for all `v ≠ 0`. -/
def Beaten (s : Shape) (M : Nat) (w : Nat → Cx K) (ζ : Cx K) (x : Nat → Cx K) (c : K) : Prop :=
  ∃ (Y : Nat → Nat → Cx K) (ν : K), 0 < ν ∧ (∀ v, ν * energy s.N v ≤ form s.N Y v) ∧
    Feasible s M w ζ x Y ∧ trace s.N Y < c

theorem lifted_shifted (s : Shape) (w : Nat → Cx K) (ζ : Cx K) (Y : Nat → Nat → Cx K) (x h : Nat → Cx K) (r m : Nat)
    (e : lifted s w ζ Y r m = lifted s w ζ (outer x) r m) :
    lifted s w ζ (shifted Y x h) r m = lifted s w ζ (outer fun k => x k + h k) r m := by
  have key : lifted s w ζ (shifted Y x h) r m = lifted s w ζ Y r m +
      (lifted s w ζ (outer fun k => x k + h k) r m + -lifted s w ζ (outer x) r m) := by
    unfold lifted shifted
    rw [← sum_neg, ← sum_add, ← sum_add]; apply sum_congr; intro i _
    rw [← sum_neg, ← sum_add, ← sum_add]; apply sum_congr; intro j _
    cring
  rw [key, e]; cring

/-- For a continuous bound the signals that are beaten form an open set. -/
theorem beaten_open (s : Shape) (M : Nat) (w : Nat → Cx K) (ζ : Cx K) {c : (Nat → Cx K) → K} (hc : IsContinuous s.N c) :
    IsOpen s.N fun x => Beaten s M w ζ x (c x) := by
  rintro x ⟨Y, ν, n0, n1, ⟨hY, hD⟩, ht⟩
  obtain ⟨a, ha, hae⟩ := halves (sub_pos ht)
  obtain ⟨r1, p1, q1⟩ := hc x a ha
  obtain ⟨r2, p2, q2⟩ := energy_continuous s.N x a ha
  obtain ⟨b, hb, hbe⟩ := halves n0
  obtain ⟨l, l0, _, _, l1⟩ := exists_small hb (energy_nonneg s.N x)
  obtain ⟨r3, p3, _, _, q3⟩ := exists_small hb (le_of_lt (inv_pos l0))
  obtain ⟨r4, p4, a1, a2⟩ := exists_min p1 p2
  obtain ⟨r5, p5, a3, a4⟩ := exists_min p4 p3
  refine ⟨r5, p5, fun h hh => ?_⟩
  have hm := shifted_margin n1 (le_refl (energy s.N x)) (le_of_lt (lt_of_lt_of_le hh a4)) l0
  have hν : 0 < ν + -(l * energy s.N x + l⁻¹ * r3) := by
    apply sub_pos; rw [← hbe, mul_comm l⁻¹]; exact add_lt_add l1 q3
  have hS := shifted_hermitian hY.1 x h
  refine ⟨shifted Y x h, _, hν, hm, ⟨(posDef_of_margin hS hν hm).posSemidef, ?_⟩, ?_⟩
  · intro r hr m h1 h2
    rw [← lifted_outer]
    apply lifted_shifted
    rw [lifted_outer]; exact hD r hr m h1 h2
  · have u := (q1 h (lt_of_lt_of_le hh (le_trans a3 a1))).1
    have v := (q2 h (lt_of_lt_of_le hh (le_trans a3 a2))).2
    show trace s.N (shifted Y x h) < _
    rw [shifted_trace]
    exact pos_comb (add_pos (sub_pos u) (sub_pos v)) (comb hae.symm (by cring))

/-- The theorem of Section 4 in terms of the measured intensities. -/
theorem family_beaten {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
    {x : Nat → Cx K} (hx : Nonvanishing (T * L + 1) x) {ε : K} (hε : 0 < ε) :
    ∃ δ : K, 0 < δ ∧ ∀ t, 0 < t → t < δ → ∀ (M : Nat) (ζ : Cx K), Unimodular ζ →
      Beaten (halfShape L T) M (familyWindow L S P Q t) ζ x (keptEnergy L T S P Q x + ε) := by
  obtain ⟨δ, d0, d1⟩ := family_bound A hx hε
  refine ⟨δ, d0, fun t h1 h2 M ζ hζ => ?_⟩
  obtain ⟨Y, hY, ⟨ν, n0, n1⟩, ht, he⟩ := d1 t h1 h2
  refine ⟨Y, ν, n0, n1, ⟨(posDef_of_margin hY n0 n1).posSemidef, ?_⟩, ht⟩
  exact sameData_of_autocorr _ _ hζ hY (fun r hr d hd _ => he r (by rwa [halfShape_frames A.hop] at hr) d hd) M

/-- A sequence of positive numbers with limit zero. -/
def TendsToZero (t : Nat → K) : Prop := (∀ n, 0 < t n) ∧ ∀ ε : K, 0 < ε → ∃ n0, ∀ n, n0 ≤ n → t n < ε

/-- Section 6, fixed size: for every law giving nonvanishing signals probability one, the probability that
a positive definite matrix of trace below `‖x‖²` has the data of `x` tends to one as `t → 0`. -/
theorem failure_probability {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
    (μ : Law K (T * L + 1)) (hμ : μ.prob (Nonvanishing (T * L + 1)) = 1) {t : Nat → K} (ht : TendsToZero t)
    (M : Nat) {ζ : Cx K} (hζ : Unimodular ζ) {η : K} (hη : 0 < η) :
    ∃ n0, ∀ n, n0 ≤ n →
      1 < μ.prob (fun x => Beaten (halfShape L T) M (familyWindow L S P Q (t n)) ζ x (energy (T * L + 1) x)) + η := by
  refine μ.eventually (μ.open_event _ (nonvanishing_open _)) hμ _ (fun n => μ.open_event _ (beaten_open _ _ _ _ (energy_continuous _)))
    (fun x hx => ?_) hη
  obtain ⟨δ, d0, d1⟩ := family_beaten A hx (sub_pos (keptEnergy_lt A hx))
  obtain ⟨n0, hn⟩ := ht.2 δ d0
  refine ⟨n0, fun n h => ?_⟩
  have := d1 (t n) (ht.1 n) (hn n h) M ζ hζ
  rwa [show keptEnergy L T S P Q x + (energy (T * L + 1) x + -keptEnergy L T S P Q x) = energy (T * L + 1) x by cring] at this

end STliFT
