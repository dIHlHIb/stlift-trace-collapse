import STliFT.Basic
/-!
# Fourier intensities and autocorrelations

Equal autocorrelations give equal intensities at every frequency (`lifted_congr`), for every `ζ` of
modulus one. Conversely, if `ζ` is a primitive `N`-th root of unity and `N ≥ 2W - 1`, equal
intensities at the frequencies `1, …, N` give equal autocorrelations (`autocorr_of_lifted`).
-/
namespace STliFT
open CRing Cx
variable {K : Type} [OrderedField K]

theorem sum_mul_sum {R : Type} [CRing R] (n m : Nat) (f g : Nat → R) :
    (sum n fun i => sum m fun j => f i * g j) = sum n f * sum m g := by
  rw [← sum_mul_right]; exact sum_congr fun i _ => sum_mul_left _ _ _

/-- The lifted intensity of `x x*` is the squared modulus of the short-time Fourier transform. -/
theorem lifted_outer (s : Shape) (w : Nat → Cx K) (ζ : Cx K) (x : Nat → Cx K) (r m : Nat) :
    lifted s w ζ (outer x) r m = ofReal (normSq (stft s w ζ x r m)) := by
  rw [← mul_conj, stft, sum_conj, ← sum_mul_sum]
  apply sum_congr; intro i _; apply sum_congr; intro j _
  simp only [outer, conj_mul]; cring

theorem unimodular_pow {ζ : Cx K} (h : Unimodular ζ) (n : Nat) : ζ ^ n * conj (ζ ^ n) = 1 := by
  rw [conj_pow, ← mul_pow, mul_conj, h, ofReal_one, one_pow]

theorem frame_far (s : Shape) (w : Nat → Cx K) (r i d : Nat) (h : s.W ≤ d) :
    frame s w r i * conj (frame s w r (i + d)) = 0 := by
  unfold frame
  by_cases h1 : i ≤ r * s.L ∧ r * s.L - i < s.W
  · rw [if_neg (by omega : ¬ (i + d ≤ r * s.L ∧ r * s.L - (i + d) < s.W)), conj_zero, mul_zero]
  · rw [if_neg h1, zero_mul]

theorem autocorr_far (s : Shape) (w : Nat → Cx K) (Y : Nat → Nat → Cx K) (r d : Nat) (h : s.W ≤ d) :
    autocorr s w Y r d = 0 :=
  sum_eq_zero fun i _ => by rw [frame_far s w r i d h, zero_mul]

/-- The intensity as a trigonometric polynomial in the autocorrelations. -/
theorem lifted_eq (s : Shape) (w : Nat → Cx K) {ζ : Cx K} (hζ : Unimodular ζ) {Y : Nat → Nat → Cx K}
    (hY : Hermitian s.N Y) (r m : Nat) :
    lifted s w ζ Y r m = sum s.N fun d => if d = 0 then autocorr s w Y r 0 else
      autocorr s w Y r d * conj (ζ ^ (m * d)) + conj (autocorr s w Y r d) * ζ ^ (m * d) := by
  unfold lifted
  rw [sum_lags]
  apply sum_congr; intro d hd
  have hu := unimodular_pow hζ
  by_cases h0 : d = 0
  · subst h0
    simp only [if_pos, autocorr]
    apply sum_congr; intro i _
    simp only [conj_mul, Nat.add_zero]
    exact comb_mul (frame s w r i * Y i i * conj (frame s w r i)) (hu (m * i)) (by cring)
  · simp only [if_neg h0, autocorr]
    rw [sum_conj, ← sum_mul_right, ← sum_mul_right, ← sum_add]
    apply sum_congr; intro i hi
    rw [hY (i + d) i (by omega) (by omega), Nat.mul_add, pow_add]
    simp only [conj_mul, conj_conj]
    exact comb_mul ((frame s w r i * Y i (i + d) * conj (frame s w r (i + d)) * conj (ζ ^ (m * d)) +
      frame s w r (i + d) * conj (Y i (i + d)) * conj (frame s w r i) * ζ ^ (m * d))) (hu (m * i)) (by cring)

theorem lifted_congr (s : Shape) (w : Nat → Cx K) {ζ : Cx K} (hζ : Unimodular ζ)
    {Y Z : Nat → Nat → Cx K} (hY : Hermitian s.N Y) (hZ : Hermitian s.N Z) (r : Nat)
    (h : ∀ d, d < s.W → d < s.N → autocorr s w Y r d = autocorr s w Z r d) (m : Nat) :
    lifted s w ζ Y r m = lifted s w ζ Z r m := by
  have h2 : ∀ d, d < s.N → autocorr s w Y r d = autocorr s w Z r d := by
    intro d hd
    by_cases hW : d < s.W
    · exact h d hW hd
    · rw [autocorr_far _ _ _ _ _ (by omega), autocorr_far _ _ _ _ _ (by omega)]
  rw [lifted_eq s w hζ hY, lifted_eq s w hζ hZ]
  apply sum_congr; intro d hd
  rw [h2 d hd, h2 0 (by omega)]

theorem outer_hermitian (N : Nat) (x : Nat → Cx K) : Hermitian N (outer x) := by
  intro i j _ _; simp only [outer, conj_mul, conj_conj]; exact mul_comm _ _

theorem sameData_of_autocorr (s : Shape) (w : Nat → Cx K) {ζ : Cx K} (hζ : Unimodular ζ)
    {x : Nat → Cx K} {Y : Nat → Nat → Cx K} (hY : Hermitian s.N Y)
    (h : ∀ r, r < s.frames → ∀ d, d < s.W → d < s.N → autocorr s w Y r d = autocorr s w (outer x) r d) (M : Nat) :
    SameData s M w ζ x Y := by
  intro r hr m _ _
  rw [← lifted_outer]
  exact lifted_congr s w hζ hY (outer_hermitian _ _) r (h r hr) m

/-! ## The converse -/

theorem geometric {ω : Cx K} (N : Nat) (h : ω ^ N = 1) (h1 : ω ≠ 1) : (sum N fun m => ω ^ (m + 1)) = 0 := by
  have tele : ∀ n, (ω + -1) * (sum n fun m => ω ^ (m + 1)) = ω * (ω ^ n + -1) := by
    intro n
    induction n with
    | zero => rw [sum_zero, pow_zero]; cring
    | succ n ih => rw [sum_succ, mul_add, ih, pow_succ ω n]; cring
  apply Cx.mul_cancel (a := ω + -1) (fun e => h1 (comb e (by cring)))
  rw [tele, h]; cring

theorem primitive_eq {N : Nat} {ζ : Cx K} (h : Primitive N ζ) {a b : Nat} (hab : ζ ^ a = ζ ^ b)
    (h1 : a ≤ b) (h2 : b < a + 2 * N) : b = a ∨ b = a + N := by
  have e : ζ ^ (b - a) = 1 := by
    have h3 := unimodular_pow h.1 a
    have h4 : ζ ^ b = ζ ^ a * ζ ^ (b - a) := by rw [← pow_add]; congr 1; omega
    have h5 := congrArg (conj (ζ ^ a) * ·) (hab.trans h4)
    simp only at h5
    rw [mul_comm (conj _) (ζ ^ a), h3, ← mul_assoc, mul_comm (conj _), h3, one_mul] at h5
    exact h5.symm
  by_cases h3 : b = a
  · exact Or.inl h3
  · by_cases h4 : b - a < N
    · exact absurd e (h.2.2 _ (by omega) h4)
    · by_cases h5 : b - a = N
      · right; omega
      · exfalso
        apply h.2.2 (b - a - N) (by omega) (by omega)
        rw [← e, show b - a = (b - a - N) + N by omega, pow_add, h.2.1, mul_one, Nat.add_sub_cancel]

theorem inversion (s : Shape) (w : Nat → Cx K) {ζ : Cx K} (hζ : Primitive s.N ζ)
    (hN : 2 * s.W ≤ s.N + 1) (Y : Nat → Nat → Cx K) (r d : Nat) (hd : d < s.W) :
    (sum s.N fun m => lifted s w ζ Y r (m + 1) * ζ ^ ((m + 1) * d)) = natCast s.N * autocorr s w Y r d := by
  have hu := unimodular_pow hζ.1
  have inner : ∀ i, i < s.N → ∀ j, j < s.N →
      (sum s.N fun m => ((frame s w r i * ζ ^ ((m + 1) * i)) * Y i j * conj (frame s w r j * ζ ^ ((m + 1) * j))) * ζ ^ ((m + 1) * d))
      = if j = i + d then natCast s.N * (frame s w r i * conj (frame s w r (i + d)) * Y i (i + d)) else 0 := by
    intro i hi j hj
    have e : ∀ m, ((frame s w r i * ζ ^ ((m + 1) * i)) * Y i j * conj (frame s w r j * ζ ^ ((m + 1) * j))) * ζ ^ ((m + 1) * d)
        = (frame s w r i * conj (frame s w r j) * Y i j) * (ζ ^ i * conj (ζ ^ j) * ζ ^ d) ^ (m + 1) := by
      intro m
      rw [mul_pow, mul_pow, ← conj_pow, ← pow_mul, ← pow_mul, ← pow_mul, conj_mul, Nat.mul_comm i, Nat.mul_comm j, Nat.mul_comm d]
      cring
    rw [sum_congr fun m _ => e m, sum_mul_left]
    have root : (ζ ^ i * conj (ζ ^ j) * ζ ^ d) ^ s.N = 1 := by
      have : ∀ k, (ζ ^ k) ^ s.N = 1 := fun k => by rw [← pow_mul, Nat.mul_comm, pow_mul, hζ.2.1, one_pow]
      rw [mul_pow, mul_pow, ← conj_pow, this, this, this, conj_one, mul_one, mul_one]
    by_cases h1 : ζ ^ i * conj (ζ ^ j) * ζ ^ d = 1
    · have h2 : ζ ^ j = ζ ^ (i + d) := by
        have := congrArg (ζ ^ j * ·) h1
        simp only at this
        rw [mul_one] at this
        rw [← this, pow_add]
        exact comb_mul (ζ ^ i * ζ ^ d) (hu j) (by cring)
      rw [sum_congr fun m _ => by rw [h1, one_pow], sum_const, mul_one]
      have h3 : j = i + d ∨ i + d = j + s.N := by
        rcases Nat.le_total j (i + d) with h | h
        · rcases primitive_eq hζ h2 h (by omega) with h | h <;> omega
        · rcases primitive_eq hζ h2.symm h (by omega) with h | h <;> omega
      rcases h3 with h3 | h3
      · subst h3; rw [if_pos rfl]; exact mul_comm _ _
      · rw [if_neg (by omega)]
        have := frame_far s w r j (i - j) (by omega)
        rw [show j + (i - j) = i by omega] at this
        have h4 := congrArg conj this
        rw [conj_mul, conj_conj, conj_zero, mul_comm] at h4
        rw [h4, zero_mul, zero_mul]
    · rw [geometric _ root h1, mul_zero, if_neg]
      intro h3; apply h1
      rw [h3, pow_add, conj_mul]
      have : (ζ ^ i * conj (ζ ^ i)) * (ζ ^ d * conj (ζ ^ d)) = 1 := by rw [hu i, hu d, mul_one]
      exact comb this (by cring)
  have h1 : (sum s.N fun m => lifted s w ζ Y r (m + 1) * ζ ^ ((m + 1) * d)) =
      sum s.N fun i => sum s.N fun j => sum s.N fun m =>
        ((frame s w r i * ζ ^ ((m + 1) * i)) * Y i j * conj (frame s w r j * ζ ^ ((m + 1) * j))) * ζ ^ ((m + 1) * d) := by
    unfold lifted
    rw [sum_congr fun m _ => by rw [← sum_mul_right, sum_congr fun i _ => (sum_mul_right _ _ _).symm], sum_comm]
    exact sum_congr fun i _ => sum_comm _ _ _
  rw [h1, sum_congr fun i hi => sum_congr fun j hj => inner i hi j hj]
  have h2 : ∀ i, i < s.N → (sum s.N fun j => if j = i + d then natCast s.N * (frame s w r i * conj (frame s w r (i + d)) * Y i (i + d)) else 0)
      = if i < s.N - d then natCast s.N * (frame s w r i * conj (frame s w r (i + d)) * Y i (i + d)) else 0 := by
    intro i hi
    by_cases h : i < s.N - d
    · rw [if_pos h, sum_single (a := i + d) (by omega) fun j _ hj => if_neg hj, if_pos rfl]
    · rw [if_neg h, sum_eq_zero fun j hj => if_neg (by omega)]
  rw [sum_congr h2]
  have h3 := sum_split (s.N - d) d fun i => if i < s.N - d then natCast s.N * (frame s w r i * conj (frame s w r (i + d)) * Y i (i + d)) else 0
  rw [show s.N - d + d = s.N by omega] at h3
  rw [h3, sum_eq_zero (n := d) fun i _ => if_neg (by omega), add_zero, autocorr, ← sum_mul_left]
  exact sum_congr fun i hi => if_pos hi

theorem autocorr_of_lifted (s : Shape) (w : Nat → Cx K) {ζ : Cx K} (hζ : Primitive s.N ζ)
    (hN : 2 * s.W ≤ s.N + 1) (h0 : 0 < s.N) {Y Z : Nat → Nat → Cx K} (r : Nat)
    (h : ∀ m, 1 ≤ m → m ≤ s.N → lifted s w ζ Y r m = lifted s w ζ Z r m) (d : Nat) (hd : d < s.W) :
    autocorr s w Y r d = autocorr s w Z r d := by
  apply Cx.mul_cancel (a := natCast s.N)
  · intro e; rw [natCast_eq] at e
    exact ne_of_gt (natCast_pos (K := K) s.N h0) (ofReal_inj e)
  · rw [← inversion s w hζ hN Y r d hd, ← inversion s w hζ hN Z r d hd]
    exact sum_congr fun m hm => by rw [h (m + 1) (by omega) (by omega)]

/-- For a primitive `N`-th root of unity and `2W - 1 ≤ N`, two Hermitian matrices have the same
intensities at all `N` frequencies exactly if they have the same autocorrelations at the lags below `W`. -/
theorem lifted_iff_autocorr (s : Shape) (w : Nat → Cx K) {ζ : Cx K} (hζ : Primitive s.N ζ)
    (hN : 2 * s.W ≤ s.N + 1) (h0 : 0 < s.N) {Y Z : Nat → Nat → Cx K}
    (hY : Hermitian s.N Y) (hZ : Hermitian s.N Z) (r : Nat) :
    (∀ m, 1 ≤ m → m ≤ s.N → lifted s w ζ Y r m = lifted s w ζ Z r m) ↔
      ∀ d, d < s.W → autocorr s w Y r d = autocorr s w Z r d :=
  ⟨fun h d hd => autocorr_of_lifted s w hζ hN h0 r h d hd,
   fun h m _ _ => lifted_congr s w hζ.1 hY hZ r (fun d hd _ => h d hd) m⟩

end STliFT
