import STliFT.Joint
/-!
# Section 5, last part: the corrections depend continuously on signal and window
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

theorem Tends.mul0 {N M : Nat} {f f' : (Nat → Cx K) → (Nat → Cx K) → Cx K} {c : Cx K} (h : Tends N M f c) (h' : Tends N M f' 0) :
    Tends N M (fun h g => f h g * f' h g) 0 := (h.mul h').value (CRing.mul_comm c 0 ▸ (zero_mul c).symm)
theorem Tends.add0 {N M : Nat} {f f' : (Nat → Cx K) → (Nat → Cx K) → Cx K} (h : Tends N M f 0) (h' : Tends N M f' 0) :
    Tends N M (fun h g => f h g + f' h g) 0 := (h.add h').value (add_zero 0).symm
theorem Tends.neg0 {N M : Nat} {f : (Nat → Cx K) → (Nat → Cx K) → Cx K} (h : Tends N M f 0) :
    Tends N M (fun h g => -f h g) 0 := h.neg.value neg_zero.symm
theorem Tends.sum0 {N M n : Nat} {f : Nat → (Nat → Cx K) → (Nat → Cx K) → Cx K} (h : ∀ i, i < n → Tends N M (f i) 0) :
    Tends N M (fun h g => STliFT.sum n fun i => f i h g) 0 := (Tends.sum h).value (sum_eq_zero fun _ _ => rfl).symm
theorem Tends.pt0 {N M : Nat} {f : (Nat → Cx K) → (Nat → Cx K) → Cx K} (h : Tends N M f 0) (a i : Nat) :
    Tends N M (fun h g => pt a (f h g) i) 0 := by
  unfold pt; by_cases e : i = a
  · simp only [if_pos e]; exact h
  · simp only [if_neg e]; exact Tends.const 0

theorem autocorr_real (s : Shape) (w : Nat → Cx K) {E : Nat → Nat → Cx K} (hE : Hermitian s.N E) (r : Nat) :
    autocorr s w E r 0 = ofReal (autocorr s w E r 0).re := by
  apply real_of_conj
  unfold autocorr
  rw [sum_conj]
  apply sum_congr; intro i hi
  simp only [Nat.add_zero, conj_mul, conj_conj]
  rw [← hE i i hi hi]; cring

section
variable {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q) {w : Nat → Cx K}
  (hw : ∀ k, k < 2 * L → w k ≠ 0) (hD : detG L P Q w ≠ 0) {N : Nat}
  {R : (Nat → Cx K) → (Nat → Cx K) → Nat → Nat → Cx K}
  (hR : ∀ r d, r < T + 2 → d < 2 * L → Tends N (2 * L) (fun h g => R h g r d) 0)

theorem tends_normSq {k : Nat} (hk : k < 2 * L) :
    Tends N (2 * L) (fun _ g => ofReal (normSq (w k + g k))) (ofReal (normSq (w k))) := (Tends.second w hk).normSq

theorem tends_pair {i j : Nat} (hi : i < 2 * L) (hj : j < 2 * L) :
    Tends N (2 * L) (fun _ g => (w i + g i) * conj (w j + g j)) (w i * conj (w j)) := (Tends.second w hi).mul (Tends.second w hj).conj

include hw in
theorem tends_recip {i j : Nat} (hi : i < 2 * L) (hj : j < 2 * L) :
    Tends N (2 * L) (fun _ g => recip ((w i + g i) * conj (w j + g j))) (recip (w i * conj (w j))) :=
  (tends_pair hi hj).recip (Cx.mul_ne_zero (hw i hi) fun e => hw j hj (by rw [← conj_conj (w j), e, conj_zero]))

include hw in
theorem tends_inv {k : Nat} (hk : k < 2 * L) :
    Tends N (2 * L) (fun _ g => ofReal (normSq (w k + g k))⁻¹) (ofReal (normSq (w k))⁻¹) :=
  (tends_normSq hk).inv (ne_of_gt (normSq_pos (hw k hk)))

include A in
theorem tends_det : Tends N (2 * L) (fun _ g => ofReal (detG L P Q fun k => w k + g k)) (ofReal (detG L P Q w)) := by
  have p := A.P_range
  have q := A.Q_range
  have h := ((tends_normSq (L := L) (N := N) (w := w) (k := L - P) (by omega)).mul (tends_normSq (L := L) (N := N) (w := w) (k := 2 * L - Q) (by omega))).add
    ((tends_normSq (L := L) (N := N) (w := w) (k := 2 * L - P) (by omega)).mul (tends_normSq (L := L) (N := N) (w := w) (k := L - Q) (by omega))).neg
  refine (h.congr fun _ g => ?_).value ?_ <;> (unfold detG; simp only [ofReal_add, ofReal_neg, ofReal_mul])

include A hw hR in
theorem tends_first : Tends N (2 * L) (fun h g => ofReal (first (fun k => w k + g k) fun r => (R h g r 0).re)) 0 := by
  have hL := A.hop
  exact ((tends_inv hw (N := N) (k := 0) (by omega)).mul0 (hR 0 0 (by omega) (by omega)).re).congr fun _ _ => by
    unfold first; rw [ofReal_mul]

include A hw hR in
theorem tends_rest (r : Nat) (hr : r < T + 2) :
    Tends N (2 * L) (fun h g => ofReal (rest L (fun k => w k + g k) (fun r => (R h g r 0).re) r)) 0 := by
  have hL := A.hop
  unfold rest
  by_cases c : r = 1
  · simp only [if_pos c]
    exact ((hR r 0 hr (by omega)).re.add0 ((tends_normSq (L := L) (N := N) (w := w) (k := L) (by omega)).mul0 (tends_first A hw hR)).neg0).congr fun _ _ => by
      rw [ofReal_add, ofReal_neg, ofReal_mul]
  · simp only [if_neg c]
    exact (hR r 0 hr (by omega)).re.congr fun _ _ => by rw [neg_zero, add_zero]

include A hw hR in
theorem tends_forward (r : Nat) (hr : r < T + 2) :
    Tends N (2 * L) (fun h g => ofReal (forwardG L P (fun k => w k + g k) (fun r => (R h g r 0).re) r)) 0 := by
  have p := A.P_range
  induction r with
  | zero => exact Tends.const 0
  | succ r ih =>
    refine ((tends_inv hw (k := L - P) (by omega)).mul0 ((tends_rest A hw hR (r + 1) hr).add0
      ((tends_normSq (L := L) (N := N) (w := w) (k := 2 * L - P) (by omega)).mul0 (ih (by omega))).neg0)).congr fun _ _ => ?_
    simp only [forwardG, ofReal_add, ofReal_neg, ofReal_mul]

include A hw hR in
theorem tends_rhs : Tends N (2 * L) (fun h g => ofReal (rhsG L T P (fun k => w k + g k) fun r => (R h g r 0).re)) 0 := by
  have p := A.P_range
  refine ((tends_rest A hw hR T (by omega)).add0 ((tends_normSq (L := L) (N := N) (w := w) (k := 2 * L - P) (by omega)).mul0
    (tends_forward A hw hR (T - 1) (by omega))).neg0).congr fun _ _ => ?_
  simp only [rhsG, ofReal_add, ofReal_neg, ofReal_mul]

include A hw hR hD in
theorem tends_last : Tends N (2 * L) (fun h g => ofReal (lastG L T P Q (fun k => w k + g k) fun r => (R h g r 0).re)) 0 := by
  have p := A.P_range
  refine (((tends_det A).inv hD).mul0 (((tends_normSq (L := L) (N := N) (w := w) (k := L - P) (by omega)).mul0 (hR (T + 1) 0 (by omega) (by omega)).re).add0
    ((tends_normSq (L := L) (N := N) (w := w) (k := 2 * L - P) (by omega)).mul0 (tends_rhs A hw hR)).neg0)).congr fun _ _ => ?_
  simp only [lastG, ofReal_add, ofReal_neg, ofReal_mul]

include A hw hR hD in
theorem tends_diag (r : Nat) (hr : r < T + 2) :
    Tends N (2 * L) (fun h g => ofReal (diagG L T P Q (fun k => w k + g k) (fun r => (R h g r 0).re) r)) 0 := by
  have p := A.P_range
  have q := A.Q_range
  unfold diagG
  by_cases c : r = T
  · simp only [if_pos c]
    refine (((tends_det A).inv hD).mul0 (((tends_normSq (L := L) (N := N) (w := w) (k := 2 * L - Q) (by omega)).mul0 (tends_rhs A hw hR)).add0
      ((tends_normSq (L := L) (N := N) (w := w) (k := L - Q) (by omega)).mul0 (hR (T + 1) 0 (by omega) (by omega)).re).neg0)).congr fun _ _ => ?_
    simp only [ofReal_add, ofReal_neg, ofReal_mul]
  · simp only [if_neg c]; exact tends_forward A hw hR r hr

include A hw hR in
theorem tends_short {d : Nat} (hd : d < L) :
    Tends N (2 * L) (fun h g => alphaG L S (fun k => w k + g k) (R h g) d) 0 ∧
    Tends N (2 * L) (fun h g => betaG L T S (fun k => w k + g k) (R h g) d) 0 := by
  obtain ⟨s1, s2⟩ := short_spec A hd
  have b1 := A.sub _ s1
  have b2 := A.sub _ s2
  exact ⟨(tends_recip hw (by omega) (by omega)).mul0 (hR 1 d (by omega) (by omega)),
    (tends_recip hw (by omega) (by omega)).mul0 (hR (T + 1) d (by omega) (by omega))⟩

include A hw hR in
theorem tends_gamma {r d : Nat} (hr : r < T + 2) (h1 : 1 ≤ d) (h2 : d < 2 * L) :
    Tends N (2 * L) (fun h g => gammaG L T S (fun k => w k + g k) (R h g) r d) 0 := by
  obtain ⟨s1, j, s2, s3⟩ := cross_spec A h1 h2
  have b1 := A.sub _ s1
  have b2 := A.sub _ s2
  refine (tends_recip hw (by omega) (by omega)).mul0 ((hR r d hr h2).add0 (Tends.neg0 ?_))
  unfold spillG
  by_cases c : d < L
  · obtain ⟨u1, u2⟩ := short_spec A c
    have v1 := A.sub _ u1
    have v2 := A.sub _ u2
    obtain ⟨ta, tb⟩ := tends_short A hw hR c
    simp only [if_pos c]
    refine Tends.add0 ?_ ?_
    · by_cases e : r = 2
      · simp only [if_pos e]; exact (tends_pair (by omega) (by omega)).mul0 ta
      · simp only [if_neg e]; exact Tends.const 0
    · by_cases e : r = T
      · simp only [if_pos e]; exact (tends_pair (by omega) (by omega)).mul0 tb
      · simp only [if_neg e]; exact Tends.const 0
  · simp only [if_neg c]; exact Tends.const 0

include A hw hR hD in
theorem tends_corr (i j : Nat) : Tends N (2 * L) (fun h g => corrG L T S P Q (fun k => w k + g k) (R h g) i j) 0 := by
  have hL := A.hop
  have hT := A.blocks
  have lag : ∀ d i, 1 ≤ d → Tends N (2 * L) (fun h g => corrLagG L T S (fun k => w k + g k) (R h g) d i) 0 := by
    intro d i h1
    unfold corrLagG
    by_cases h2 : d < 2 * L
    · simp only [if_pos h2]
      refine Tends.add0 ?_ (Tends.add0 ?_ (Tends.sum0 fun q hq => (tends_gamma A hw hR (by omega) h1 h2).pt0 _ _))
      · by_cases h : d < L
        · simp only [if_pos h]
          obtain ⟨ta, tb⟩ := tends_short A hw hR h
          exact (ta.pt0 _ _).add0 (tb.pt0 _ _)
        · simp only [if_neg h]; exact Tends.const 0
      · by_cases h : d = L
        · simp only [if_pos h]
          exact Tends.pt0 ((tends_recip hw (by omega) (by omega)).mul0 (hR 1 L (by omega) (by omega))) _ _
        · simp only [if_neg h]; exact Tends.const 0
    · simp only [if_neg h2]; exact Tends.const 0
  unfold corrG
  by_cases h : i = j
  · simp only [if_pos h]
    exact ((tends_first A hw hR).pt0 _ _).add0 ((Tends.sum0 fun q hq => (tends_diag A hw hD hR (q + 1) (by omega)).pt0 _ _).add0
      ((tends_last A hw hD hR).pt0 _ _))
  · simp only [if_neg h]
    by_cases h1 : i < j
    · simp only [if_pos h1]; exact lag _ _ (by omega)
    · simp only [if_neg h1]; exact (lag _ _ (by omega)).conj.value conj_zero.symm

end

end STliFT
