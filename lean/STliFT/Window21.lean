import STliFT.Positive
/-!
# The windows of Sections 2 and 3

Length 21, hop 5, width 10, six frames. Taps 0 and 5 have the value `s`, the others are 1.
Dividing the signal by `s` at the multiples of 5 turns the problem for this window into the
problem for the window with all taps 1.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- Length 21, hop 5, width 10. -/
def shape21 : Shape := ⟨21, 5, 10⟩

theorem shape21_frames : shape21.frames = 6 := by decide

/-- The taps of the window, `s` at 0 and 5, otherwise 1. -/
def tap (s : Int) (k : Nat) : Int := if k = 0 ∨ k = 5 then s else 1

/-- The window as a complex vector. -/
def window21 (s : Int) : Nat → Cx K := fun k => ofReal (tap s k : K)

/-- `F i`, equal to `s` at the multiples of 5 and to 1 elsewhere. -/
def scale (s : Int) (i : Nat) : Int := if i % 5 = 0 then s else 1

def active (r i : Nat) : Bool := decide (i ≤ r * 5) && decide (r * 5 - i < 10)

/-- `F⁻¹ z`. -/
def scaledSignal (s : Int) (z : Nat → Cx K) : Nat → Cx K := fun i => ofReal (scale s i : K)⁻¹ * z i

/-- `F⁻¹ M F⁻¹`. -/
def scaledMatrix (s : Int) (M : Nat → Nat → Cx K) : Nat → Nat → Cx K := fun i j =>
  ofReal (scale s i : K)⁻¹ * M i j * ofReal (scale s j : K)⁻¹

theorem scale_pos {s : Int} (hs : 0 < s) (i : Nat) : 0 < scale s i := by
  unfold scale; split
  · exact hs
  · decide

theorem frame_scale {s : Int} (hs : 0 < s) (r i : Nat) :
    frame shape21 (window21 (K := K) s) r i * ofReal (scale s i : K)⁻¹ = if active r i then 1 else 0 := by
  unfold frame shape21 active
  dsimp only
  by_cases h : i ≤ r * 5 ∧ r * 5 - i < 10
  · rw [if_pos h, if_pos (by simp [h.1, h.2]), window21, ← ofReal_mul]
    have : tap s (r * 5 - i) = scale s i := by
      unfold tap scale
      by_cases h1 : i % 5 = 0
      · rw [if_pos h1, if_pos (by omega)]
      · rw [if_neg h1, if_neg (by omega)]
    rw [this, mul_inv _ (ne_of_gt (cast_pos (scale_pos hs i)))]; rfl
  · rw [if_neg h, zero_mul, if_neg (by simp; omega)]

theorem conj_frame_scale {s : Int} (hs : 0 < s) (r i : Nat) :
    conj (frame shape21 (window21 (K := K) s) r i) * ofReal (scale s i : K)⁻¹ = if active r i then 1 else 0 := by
  have := congrArg conj (frame_scale (K := K) hs r i)
  rw [conj_mul, conj_ofReal] at this
  rw [this]; split
  · exact conj_one
  · exact conj_zero

theorem autocorr_scaled {s : Int} (hs : 0 < s) (M : Nat → Nat → Cx K) (r d : Nat) :
    autocorr shape21 (window21 s) (scaledMatrix s M) r d =
      sum (21 - d) fun i => if active r i && active r (i + d) then M i (i + d) else 0 := by
  unfold autocorr scaledMatrix
  apply sum_congr; intro i _
  have h1 := frame_scale (K := K) hs r i
  have h2 := conj_frame_scale (K := K) hs r (i + d)
  rw [show frame shape21 (window21 s) r i * conj (frame shape21 (window21 s) r (i + d)) *
      (ofReal (scale s i : K)⁻¹ * M i (i + d) * ofReal (scale s (i + d) : K)⁻¹) =
      (frame shape21 (window21 s) r i * ofReal (scale s i : K)⁻¹) *
      (conj (frame shape21 (window21 s) r (i + d)) * ofReal (scale s (i + d) : K)⁻¹) * M i (i + d) by cring, h1, h2]
  cases active r i <;> cases active r (i + d) <;> simp [one_mul, zero_mul, mul_zero]

theorem outer_scaled (s : Int) (z : Nat → Cx K) :
    outer (scaledSignal s z) = scaledMatrix s (outer z) := by
  funext i j; unfold outer scaledSignal scaledMatrix; rw [conj_mul, conj_ofReal]; cring

theorem scaled_hermitian {s : Int} {M : Nat → Nat → Cx K} (h : Hermitian 21 M) : Hermitian 21 (scaledMatrix s M) := by
  intro i j hi hj
  unfold scaledMatrix; rw [conj_mul, conj_mul, conj_ofReal, conj_ofReal, ← h i j hi hj]; cring

theorem form_scaled (s : Int) (M : Nat → Nat → Cx K) (v : Nat → Cx K) :
    form 21 (scaledMatrix s M) v = form 21 M (scaledSignal s v) := by
  unfold form scaledMatrix scaledSignal; congr 1
  exact sum_congr fun i _ => sum_congr fun j _ => by rw [conj_mul, conj_ofReal]; cring

/-- Same autocorrelations for `F⁻¹ M F⁻¹` and `F⁻¹ z`, once the difference `M - z z*` has zero sums. -/
theorem autocorr_eq_of_sums {s : Int} (hs : 0 < s) {M E : Nat → Nat → Cx K} {z : Nat → Cx K}
    (hM : ∀ i j, M i j = outer z i j + E i j) (r d : Nat)
    (h : (sum (21 - d) fun i => if active r i && active r (i + d) then E i (i + d) else 0) = 0) :
    autocorr shape21 (window21 s) (scaledMatrix s M) r d =
      autocorr shape21 (window21 s) (outer (scaledSignal s z)) r d := by
  rw [outer_scaled, autocorr_scaled hs, autocorr_scaled hs, ← add_zero (sum _ fun i => ite _ (outer z i (i + d)) 0), ← h, ← sum_add]
  apply sum_congr; intro i _
  split
  · exact hM _ _
  · exact (add_zero _).symm

/-! ## With unit taps the data fix the trace -/

theorem frame_count : ∀ i, i < 21 → (sum 6 fun r => if active r i then (1 : Int) else 0) = 2 := by decide

theorem trace_of_autocorr {Y Z : Nat → Nat → Cx K}
    (h : ∀ r, r < 6 → autocorr shape21 (window21 1) Y r 0 = autocorr shape21 (window21 1) Z r 0) :
    trace 21 Y = trace 21 Z := by
  have key : ∀ Y : Nat → Nat → Cx K, (sum 6 fun r => autocorr shape21 (window21 1) Y r 0) = ofReal ((2 : Int) : K) * sum 21 fun i => Y i i := by
    intro Y
    have hY : scaledMatrix 1 Y = Y := by
      funext i j
      have e : ofReal (scale 1 i : K)⁻¹ = 1 ∧ ofReal (scale 1 j : K)⁻¹ = 1 := by
        have : ∀ i, (scale 1 i : K)⁻¹ = 1 := fun i => by
          have h1 : ((scale 1 i : Int) : K) = 1 := by unfold scale; split <;> exact cast_one
          have h2 := mul_inv (scale 1 i : K) (by rw [h1]; exact fun e => zero_ne_one e.symm)
          rw [h1, one_mul] at h2
          rw [h1, h2]
        rw [this, this]; exact ⟨rfl, rfl⟩
      unfold scaledMatrix; rw [e.1, e.2, one_mul, mul_one]
    rw [← hY, sum_congr fun r _ => autocorr_scaled (by decide) Y r 0, hY]
    simp only [Nat.sub_zero, Nat.add_zero, Bool.and_self]
    rw [sum_comm, ← sum_mul_left]
    apply sum_congr; intro i hi
    have := congrArg (fun z : Int => ofReal (z : K)) (frame_count i hi)
    dsimp only at this
    rw [← this, ← sum_cast, sum_ofReal, ← sum_mul_right]
    apply sum_congr; intro r _
    split
    · rw [cast_one, ofReal_one, one_mul]
    · rw [cast_zero, ofReal_zero, zero_mul]
  have h1 := (key Y).symm.trans ((sum_congr h).trans (key Z))
  have h2 := Cx.mul_cancel (fun e => cast_ne (K := K) (a := 2) (by decide) (ofReal_inj e)) h1
  unfold trace; rw [← sum_re, h2, sum_re]

/-- For the window with all taps 1 every feasible matrix has the trace of the true lift. -/
theorem unit_trace {ζ : Cx K} (hζ : Primitive 21 ζ) {x : Nat → Cx K} {Z : Nat → Nat → Cx K}
    (h : SameData shape21 21 (window21 1) ζ x Z) : trace 21 Z = energy 21 x := by
  rw [← trace_outer]
  apply trace_of_autocorr; intro r hr
  refine autocorr_of_lifted shape21 _ hζ (by decide) (by decide) r (fun m h1 h2 => ?_) 0 (by decide)
  rw [h r (by rw [shape21_frames]; exact hr) m h1 h2, lifted_outer]

/-! ## Arithmetic with reciprocals -/

theorem small_sum {p q r e : Int} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r)
    (h : e * q * r + p * p * r < p * q) :
    (p : K)⁻¹ * (e : K) + (p : K)⁻¹⁻¹ * (q : K)⁻¹ < (r : K)⁻¹ := by
  have hP := cast_pos (K := K) hp
  have hQ := cast_pos (K := K) hq
  have hR := cast_pos (K := K) hr
  have h1 := mul_lt_mul_left (cast_lt (K := K) h) (mul_pos _ _ (mul_pos _ _ (inv_pos hP) (inv_pos hQ)) (inv_pos hR))
  simp only [cast_add, cast_mul] at h1
  have eP := mul_inv (p : K) (ne_of_gt hP)
  have eQ := mul_inv (q : K) (ne_of_gt hQ)
  have eR := mul_inv (r : K) (ne_of_gt hR)
  have eI : (p : K)⁻¹⁻¹ = p := by
    apply STliFT.mul_cancel (ne_of_gt (inv_pos hP))
    rw [mul_inv _ (ne_of_gt (inv_pos hP)), inv_mul (ne_of_gt hP)]
  rw [eI]
  generalize (p : K)⁻¹ = a at *
  generalize (q : K)⁻¹ = b at *
  generalize (r : K)⁻¹ = c at *
  rw [show a * b * c * ((e : K) * q * r + p * p * r) = a * e * (q * b) * (r * c) + (p * a) * p * b * (r * c) by cring,
    show a * b * c * ((p : K) * q) = (p * a) * (q * b) * c by cring, eP, eQ, eR] at h1
  simpa only [one_mul, mul_one] using h1

end STliFT
