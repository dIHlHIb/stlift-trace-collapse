import STliFT.Law
/-!
# Section 6, second part: growing dimensions

For `L = m² + 1` and `S = {1, …, m} ∪ {1 + j m : 1 ≤ j ≤ m}` the set `J` has `1 + T (2m + 2)` of the
`N = T L + 1` indices. For exchangeable laws the windows can be chosen so that the least trace is an
arbitrarily small fraction of the energy, with probability tending to one.
-/
namespace STliFT
open CRing Cx OrderedField

/-- `{1, …, m} ∪ {1 + j m : 1 ≤ j ≤ m}`. -/
def ruler (m : Nat) (j : Nat) : Bool := decide (1 ≤ j ∧ j ≤ m * m + 1 ∧ (j ≤ m ∨ (j - 1) % m = 0))

theorem ruler_admissible {m T P Q : Nat} (hm : 3 ≤ m) (hT : 4 ≤ T) (hP : 1 ≤ P ∧ P ≤ m * m + 1)
    (hQ : 1 ≤ Q ∧ Q ≤ m * m + 1) (hP' : ruler m P = false) (hQ' : ruler m Q = false) (hPQ : P ≠ Q) :
    Admissible (m * m + 1) T (ruler m) P Q where
  hop := by omega
  blocks := hT
  sub := fun j h => by have := of_decide_eq_true h; exact ⟨this.1, this.2.1⟩
  diff := fun d hd => by
    have h3 := Nat.mul_le_mul_right m hm
    by_cases h0 : d = 0
    · subst h0
      exact ⟨1, decide_eq_true ⟨by omega, by omega, Or.inl (by omega)⟩, decide_eq_true ⟨by omega, by omega, Or.inl (by omega)⟩⟩
    · have e := Nat.div_add_mod (d - 1) m
      have l := Nat.mod_lt (d - 1) (show m > 0 by omega)
      generalize (d - 1) / m = k at *
      generalize (d - 1) % m = r at *
      have hs : m - r + d = m * (k + 1) + 1 := by rw [Nat.mul_succ]; omega
      refine ⟨m - r, decide_eq_true ⟨by omega, by omega, Or.inl (by omega)⟩, decide_eq_true ⟨by omega, ?_, Or.inr ?_⟩⟩
      · rw [hs]
        have hk : k < m := by
          rcases Nat.lt_or_ge k m with h | h
          · exact h
          · have := Nat.mul_le_mul_left m h; omega
        have := Nat.mul_le_mul_left m (show k + 1 ≤ m from hk)
        omega
      · rw [hs, Nat.add_sub_cancel, Nat.mul_mod_right]
  P_range := hP
  Q_range := hQ
  P_notin := hP'
  Q_notin := hQ'
  distinct := hPQ
  third := by
    have h3 := Nat.mul_le_mul_right m hm
    have no : ∀ c, 1 ≤ c → c ≤ 2 → ruler m (m + 1 + c) = false ∧ ruler m (2 * m + 1 + (c - 1) + (if m = 3 then 0 else 0) + 0) = ruler m (2 * m + c) := by
      intro c h1 h2
      refine ⟨decide_eq_false ?_, by congr 1; split <;> omega⟩
      rintro ⟨_, _, h | h⟩
      · omega
      · rw [show m + 1 + c - 1 = m + c by omega, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at h; omega
    have no2 : ruler m (2 * m + 2) = false := by
      refine decide_eq_false ?_
      rintro ⟨_, _, h | h⟩
      · omega
      · rw [show 2 * m + 2 - 1 = 1 + m * 2 by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h; omega
    by_cases a : m + 2 ≠ P ∧ m + 2 ≠ Q
    · exact ⟨m + 2, by omega, by omega, (no 1 (by omega) (by omega)).1, a.1, a.2⟩
    · by_cases b : m + 3 ≠ P ∧ m + 3 ≠ Q
      · exact ⟨m + 3, by omega, by omega, (no 2 (by omega) (by omega)).1, b.1, b.2⟩
      · exact ⟨2 * m + 2, by omega, by omega, no2, by omega, by omega⟩

/-! ## Counting the retained indices -/

/-- Number of indices below `n` with a property. -/
def count (n : Nat) (p : Nat → Bool) : Nat := match n with
  | 0 => 0
  | n + 1 => count n p + (p n).toNat

theorem count_congr {n : Nat} {p q : Nat → Bool} (h : ∀ i, i < n → p i = q i) : count n p = count n q := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count]; rw [ih fun i hi => h i (by omega), h n (by omega)]

theorem count_add (m n : Nat) (p : Nat → Bool) : count (m + n) p = count m p + count n fun i => p (m + i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [← Nat.add_assoc]; simp only [count]; rw [ih, Nat.add_assoc]

theorem count_none {n : Nat} {p : Nat → Bool} (h : ∀ i, i < n → p i = false) : count n p = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count]; rw [ih fun i hi => h i (by omega), h n (by omega)]; rfl

theorem count_all {n : Nat} {p : Nat → Bool} (h : ∀ i, i < n → p i = true) : count n p = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [count]; rw [ih fun i hi => h i (by omega), h n (by omega)]; rfl

theorem count_insert {n a : Nat} (ha : a < n) {p : Nat → Bool} (h : p a = false) :
    count n (fun i => p i || i == a) = count n p + 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [count]
    by_cases e : a = n
    · subst e
      rw [count_congr (q := p) fun i hi => by simp; omega, h]; simp
    · rw [ih (by omega), show (n == a) = false by simp; omega, Bool.or_false]; omega

theorem count_ruler {m : Nat} (hm : 1 ≤ m) : count (m * m + 1) (fun k => ruler m (k + 1)) = 2 * m := by
  have key : ∀ n, 1 ≤ n → count (m * n + 1) (fun k => decide (k < m ∨ k % m = 0)) = m + n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      intro _
      by_cases h0 : n = 0
      · subst h0
        rw [Nat.zero_add, Nat.mul_one, count_all fun i hi => ?_]
        by_cases h : i = m
        · subst h; simp
        · simp; left; omega
      · rw [show m * (n + 1) + 1 = m * n + 1 + ((m - 1) + 1) by rw [Nat.mul_succ]; omega, count_add, ih (by omega)]
        simp only [count]
        have hb : m * 1 ≤ m * n := Nat.mul_le_mul_left m (by omega)
        rw [count_none fun i hi => ?_, show m * n + 1 + (m - 1) = m * (n + 1) by rw [Nat.mul_succ]; omega, Nat.mul_mod_right]
        · simp; omega
        · simp only [decide_eq_false_iff_not]
          rintro (h | h)
          · omega
          · rw [show m * n + 1 + i = (1 + i) + m * n by omega, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)] at h; omega
  rw [Nat.two_mul, ← key m hm]
  apply count_congr; intro k hk
  unfold ruler
  apply decide_eq_decide.2
  rw [Nat.add_sub_cancel]
  constructor
  · rintro ⟨_, _, h | h⟩
    · left; omega
    · exact Or.inr h
  · rintro (h | h)
    · exact ⟨by omega, by omega, Or.inl (by omega)⟩
    · exact ⟨by omega, by omega, Or.inr h⟩

theorem count_kept {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q) :
    count (T * L + 1) (keptSet L S P Q) = 1 + T * (count L (fun k => S (k + 1)) + 2) := by
  have hL := A.hop
  have one : count L (fun k => S (k + 1) || k + 1 == P || k + 1 == Q) = count L (fun k => S (k + 1)) + 2 := by
    have p1 := A.P_range
    have q1 := A.Q_range
    have e1 := count_insert (n := L) (a := P - 1) (by omega) (p := fun k => S (k + 1)) (by dsimp only; rw [show P - 1 + 1 = P by omega]; exact A.P_notin)
    have e2 := count_insert (n := L) (a := Q - 1) (by omega) (p := fun k => S (k + 1) || k == P - 1) (by
      dsimp only; rw [show Q - 1 + 1 = Q by omega, A.Q_notin]; simp; have := A.distinct; omega)
    rw [show count L (fun k => S (k + 1) || k + 1 == P || k + 1 == Q) = count L (fun k => S (k + 1) || k == P - 1 || k == Q - 1) from
      count_congr fun i _ => by
        rw [show (i + 1 == P) = (i == P - 1) by rw [Bool.eq_iff_iff]; simp; omega, show (i + 1 == Q) = (i == Q - 1) by rw [Bool.eq_iff_iff]; simp; omega]]
    rw [e2, e1]
  have locs : ∀ q k, k < L → loc L (q * L + 1 + k) = k + 1 := by
    intro q k hk
    unfold loc
    rw [show q * L + 1 + k + L - 1 = k + (q + 1) * L by rw [Nat.succ_mul]; omega, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
  clear hL
  generalize hT : T = n
  clear hT
  induction n with
  | zero =>
    rw [Nat.zero_mul, Nat.zero_mul, count_all fun i hi => ?_]
    apply fixed_kept A
    unfold fixedSet
    have : i = 0 := by omega
    subst this; rfl
  | succ n ih =>
    rw [show (n + 1) * L + 1 = n * L + 1 + L by rw [Nat.succ_mul]; omega, count_add, ih, ← one,
      count_congr (n := L) (p := fun i => keptSet L S P Q (n * L + 1 + i)) (q := fun k => S (k + 1) || k + 1 == P || k + 1 == Q) fun i hi => by unfold keptSet; dsimp only; rw [locs n i hi]]
    have := Nat.succ_mul n (count L (fun k => S (k + 1) || k + 1 == P || k + 1 == Q))
    rw [this]; omega

/-! ## Rotations and exchangeable laws -/

section
variable {K : Type} [OrderedField K]

theorem sum_count (n : Nat) (p : Nat → Bool) (c : K) : (sum n fun i => if p i then c else 0) = natCast (count n p) * c := by
  induction n with
  | zero => exact (zero_mul _).symm
  | succ n ih =>
    rw [sum_succ, ih]; simp only [count]
    cases p n
    · simp only [Bool.false_eq_true, if_false, Bool.toNat_false, Nat.add_zero, add_zero]
    · simp only [if_true, Bool.toNat_true, natCast]; cring

theorem sum_rotate {n k : Nat} (hk : k < n) (f : Nat → K) : (sum n fun i => f ((i + k) % n)) = sum n f := by
  have h1 := sum_split (n - k) k fun i => f ((i + k) % n)
  have h2 := sum_split k (n - k) f
  rw [show n - k + k = n by omega] at h1
  rw [show k + (n - k) = n by omega] at h2
  rw [h1, h2, add_comm]
  congr 1
  · exact sum_congr fun i hi => by rw [show n - k + i + k = i + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · exact sum_congr fun i hi => by rw [Nat.mod_eq_of_lt (by omega), Nat.add_comm]

/-- The entries of the signal in another order. -/
def reorder (σ : Nat → Nat) (x : Nat → Cx K) : Nat → Cx K := fun i => x (σ i)

/-- A permutation of `{0, …, N - 1}`. -/
def IsPerm (N : Nat) (σ : Nat → Nat) : Prop := (∀ i, i < N → σ i < N) ∧ ∀ i j, i < N → j < N → σ i = σ j → i = j

/-- The law does not change when the entries of the signal are permuted. It suffices to know this on
open sets, which generate the Borel sets. -/
def Exchangeable {N : Nat} (μ : Law K N) : Prop :=
  ∀ σ, IsPerm N σ → ∀ U, IsOpen N U → μ.prob (fun x => U (reorder σ x)) = μ.prob U

theorem rotate_perm {N k : Nat} : IsPerm N fun i => (i + k) % N := by
  constructor
  · intro i hi; exact Nat.mod_lt _ (by omega)
  · intro i j hi hj h
    have a := Nat.div_add_mod (i + k) N
    have b := Nat.div_add_mod (j + k) N
    dsimp only at h
    rw [h] at a
    generalize (j + k) % N = r at *
    rcases Nat.lt_trichotomy ((i + k) / N) ((j + k) / N) with c | c | c
    · have := Nat.mul_le_mul_left N c; rw [Nat.mul_succ] at this; omega
    · rw [c] at a; omega
    · have := Nat.mul_le_mul_left N c; rw [Nat.mul_succ] at this; omega

theorem energy_rotate {N k : Nat} (hk : k < N) (x : Nat → Cx K) : energy N (reorder (fun i => (i + k) % N) x) = energy N x :=
  sum_rotate hk fun i => normSq (x i)

theorem rotate_open {N k : Nat} (hk : k < N) {U : (Nat → Cx K) → Prop} (hU : IsOpen N U) :
    IsOpen N fun x => U (reorder (fun i => (i + k) % N) x) := by
  intro x hx
  obtain ⟨ρ, h0, h1⟩ := hU _ hx
  exact ⟨ρ, h0, fun h hh => h1 (reorder (fun i => (i + k) % N) h) (by rw [energy_rotate hk]; exact hh)⟩

/-- The retained energies of all rotations add up to `|J|` times the energy. -/
theorem sum_partEnergy (N : Nat) (p : Nat → Bool) (x : Nat → Cx K) :
    (sum N fun k => partEnergy N p (reorder (fun i => (i + k) % N) x)) = natCast (count N p) * energy N x := by
  unfold partEnergy
  rw [sum_comm, ← sum_count]
  apply sum_congr; intro i hi
  split
  · rw [show energy N x = sum N (fun k => normSq (x k)) from rfl, ← sum_rotate hi fun k => normSq (x k)]
    exact sum_congr fun k _ => by unfold reorder; rw [Nat.add_comm]
  · exact sum_eq_zero fun _ _ => rfl

open Classical in
/-- 1 if the proposition holds, otherwise 0. -/
noncomputable def ind (p : Prop) : K := if p then 1 else 0
theorem ind_pos {p : Prop} (h : p) : ind (K := K) p = 1 := if_pos h
theorem ind_neg {p : Prop} (h : ¬ p) : ind (K := K) p = 0 := if_neg h

/-- If at most `c` of the events `U 0, …, U (n - 1)` hold at every point of `V`, their probabilities add
up to at most `c` times the probability of `V`. -/
theorem Law.sum_le {N : Nat} (μ : Law K N) (n : Nat) (U : Nat → (Nat → Cx K) → Prop) (hU : ∀ i, μ.Event (U i)) :
    ∀ (V : (Nat → Cx K) → Prop) (c : K), μ.Event V → (∀ x, V x → (sum n fun i => ind (K := K) (U i x)) ≤ c) →
      (sum n fun i => μ.prob fun x => V x ∧ U i x) ≤ c * μ.prob V := by
  induction n with
  | zero =>
    intro V c hV h
    by_cases hx : ∃ x, V x
    · obtain ⟨x, hx⟩ := hx
      exact mul_nonneg (h x hx) (μ.nonneg V hV)
    · rw [μ.empty fun x h1 => hx ⟨x, h1⟩, mul_zero]; exact le_refl _
  | succ n ih =>
    intro V c hV h
    have hA := μ.inter2 hV (hU n)
    have hB := μ.inter2 hV (μ.compl_event _ (hU n))
    have h1 := ih _ (c + -1) hA fun x hx => by
      have := h x hx.1
      rw [sum_succ, ind_pos hx.2] at this
      exact nonneg_comb (sub_nonneg this) (by cring)
    have h2 := ih _ c hB fun x hx => by
      have := h x hx.1
      rw [sum_succ, ind_neg hx.2, add_zero] at this
      exact this
    have e : (sum n fun i => μ.prob fun x => V x ∧ U i x) =
        (sum n fun i => μ.prob fun x => (V x ∧ U n x) ∧ U i x) + sum n fun i => μ.prob fun x => (V x ∧ ¬ U n x) ∧ U i x := by
      rw [← sum_add]; apply sum_congr; intro i _
      rw [μ.split (μ.inter2 hV (hU i)) (hU n)]
      congr 2 <;> (funext x; apply propext; constructor <;> (rintro ⟨⟨a, b⟩, c⟩; exact ⟨⟨a, c⟩, b⟩))
    rw [sum_succ, e, μ.split hV (hU n)]
    exact nonneg_comb (add_nonneg (sub_nonneg h1) (sub_nonneg h2)) (by cring)

/-- `Pr(E_J > a ‖x‖²) ≤ |J| / (a N)` for exchangeable laws. -/
theorem share_tail {N : Nat} (μ : Law K N) (hμ : Exchangeable μ) (p : Nat → Bool) {a : K} (ha : 0 < a) :
    a * natCast N * μ.prob (fun x => a * energy N x < partEnergy N p x) ≤ natCast (count N p) := by
  have hO : IsOpen (K := K) N fun x => a * energy N x < partEnergy N p x :=
    less_open ((energy_continuous N).scale ha) (partEnergy_continuous N p)
  let U : Nat → (Nat → Cx K) → Prop := fun k x => if k < N then a * energy N (reorder (fun i => (i + k) % N) x) <
    partEnergy N p (reorder (fun i => (i + k) % N) x) else False
  have hU : ∀ k, μ.Event (U k) := by
    intro k
    by_cases hk : k < N
    · simp only [U, if_pos hk]; exact μ.open_event _ (rotate_open hk hO)
    · simp only [U, if_neg hk]; exact μ.open_event _ fun _ h => h.elim
  have hai := inv_pos ha
  have h := μ.sum_le N U hU (fun _ => True) (a⁻¹ * natCast (count N p)) μ.true_event fun x _ => by
    rcases energy_nonneg N x with hx | hx
    · have h1 : (sum N fun k => a * energy N x * ind (K := K) (U k x)) ≤ natCast (count N p) * energy N x := by
        rw [← sum_partEnergy]
        apply sum_le_sum; intro k hk
        by_cases hk2 : U k x
        · rw [ind_pos hk2]
          simp only [U, if_pos hk, energy_rotate hk] at hk2
          rw [mul_one]; exact le_of_lt hk2
        · rw [ind_neg hk2, mul_zero, ← energy_restrict]; exact energy_nonneg _ _
      rw [sum_mul_left] at h1
      have h2 := mul_le_mul_left h1 (le_of_lt (mul_pos _ _ hai (inv_pos hx)))
      refine le_trans (le_of_eq ?_) (le_trans h2 (le_of_eq ?_))
      · rw [show a⁻¹ * (energy N x)⁻¹ * (a * energy N x * sum N fun k => ind (K := K) (U k x)) =
          (a * a⁻¹) * (energy N x * (energy N x)⁻¹) * sum N (fun k => ind (K := K) (U k x)) by cring, mul_inv _ (ne_of_gt ha), mul_inv _ (ne_of_gt hx)]
        cring
      · rw [show a⁻¹ * (energy N x)⁻¹ * (natCast (count N p) * energy N x) = a⁻¹ * natCast (count N p) * (energy N x * (energy N x)⁻¹) by cring, mul_inv _ (ne_of_gt hx), mul_one]
    · rw [sum_eq_zero fun k hk => ind_neg fun h => ?_]
      · exact mul_nonneg (le_of_lt hai) (natCast_nonneg _)
      · simp only [U, if_pos hk, energy_rotate hk] at h
        have h2 := partEnergy_le N p (reorder (fun i => (i + k) % N) x)
        rw [energy_rotate hk, ← hx] at h2
        rw [← hx, mul_zero] at h
        exact not_lt_of_le h2 h
  have e : (sum N fun i => μ.prob fun x => True ∧ U i x) = natCast N * μ.prob (fun x => a * energy N x < partEnergy N p x) := by
    rw [← sum_const]; apply sum_congr; intro k hk
    rw [← hμ _ (rotate_perm (k := k)) _ hO]
    congr 1; funext x; apply propext
    simp only [U, if_pos hk, true_and]
  rw [e, μ.total, mul_one] at h
  have h2 := mul_le_mul_left h (le_of_lt ha)
  rw [← mul_assoc, ← mul_assoc, mul_inv _ (ne_of_gt ha), one_mul] at h2
  exact h2

/-- Archimedean: the numbers `1/(n+1)` tend to zero. True for the real numbers. -/
def Archimedean (K : Type) [OrderedField K] : Prop := TendsToZero fun n => (natCast (n + 1) : K)⁻¹

theorem inv_le_inv {a b : K} (ha : 0 < a) (h : a ≤ b) : b⁻¹ ≤ a⁻¹ := by
  have hb := lt_of_lt_of_le ha h
  have := mul_le_mul_left h (le_of_lt (mul_pos _ _ (inv_pos ha) (inv_pos hb)))
  rwa [show a⁻¹ * b⁻¹ * a = (a * a⁻¹) * b⁻¹ by cring, show a⁻¹ * b⁻¹ * b = (b * b⁻¹) * a⁻¹ by cring,
    mul_inv _ (ne_of_gt ha), mul_inv _ (ne_of_gt hb), one_mul, one_mul] at this

theorem natCast_le {m n : Nat} (h : m ≤ n) : (natCast m : K) ≤ natCast n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [natCast_add]; exact nonneg_comb (natCast_nonneg k) (by cring)

/-- One window for each exchangeable law: with probability above `1 - 1/m - |J| / (N (η - 1/m))` the least
trace is below `η ‖x‖²`, for all `η > 1/m` at once. -/
theorem trace_fraction_at (hK : Archimedean K) {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
    (μ : Law K (T * L + 1)) (hμ : μ.prob (Nonvanishing (T * L + 1)) = 1) (hE : Exchangeable μ) {m : Nat} (hm : 1 ≤ m)
    (M : Nat) {ζ : Cx K} (hζ : Unimodular ζ) :
    ∃ t : K, 0 < t ∧ t < (natCast m)⁻¹ ∧ ∀ η : K, (natCast m)⁻¹ < η →
      1 < μ.prob (fun x => Beaten (halfShape L T) M (familyWindow L S P Q t) ζ x (η * energy (T * L + 1) x)) +
        ((natCast m)⁻¹ + natCast (1 + T * (count L (fun k => S (k + 1)) + 2)) * (natCast (T * L + 1) * (η + -(natCast m)⁻¹))⁻¹) := by
  have hmp : (0 : K) < (natCast m)⁻¹ := inv_pos (natCast_pos m hm)
  let c : (Nat → Cx K) → K := fun x => keptEnergy L T S P Q x + (natCast m)⁻¹ * energy (T * L + 1) x
  have hc : IsContinuous (T * L + 1) c := (partEnergy_continuous _ _).add ((energy_continuous _).scale hmp)
  have hN : 0 < T * L + 1 := by omega
  obtain ⟨n0, hn0⟩ := μ.eventually (μ.open_event _ (nonvanishing_open _)) hμ
    (fun n x => Beaten (halfShape L T) M (familyWindow L S P Q (natCast (n + 1))⁻¹) ζ x (c x))
    (fun n => μ.open_event _ (beaten_open _ _ _ _ hc)) (fun x hx => by
      have hx0 : 0 < energy (T * L + 1) x := energy_pos ⟨0, hN, hx 0 hN⟩
      obtain ⟨δ, d0, d1⟩ := family_beaten A hx (mul_pos _ _ hmp hx0)
      obtain ⟨n0, hn⟩ := hK.2 δ d0
      exact ⟨n0, fun n h => d1 _ (hK.1 n) (hn n h) M ζ hζ⟩) hmp
  obtain ⟨n1, hn1⟩ := hK.2 _ hmp
  refine ⟨(natCast (n0 + n1 + 1))⁻¹, hK.1 _, hn1 _ (by omega), fun η hη => ?_⟩
  have hA := hn0 (n0 + n1) (by omega)
  have ha := sub_pos hη
  have hNp : (0 : K) < natCast (T * L + 1) := natCast_pos _ hN
  have tail := share_tail μ hE (keptSet L S P Q) ha
  rw [count_kept A] at tail
  have hp := mul_pos _ _ hNp ha
  have tail2 : μ.prob (fun x => (η + -(natCast m)⁻¹) * energy (T * L + 1) x < partEnergy (T * L + 1) (keptSet L S P Q) x) ≤
      natCast (1 + T * (count L (fun k => S (k + 1)) + 2)) * (natCast (T * L + 1) * (η + -(natCast m)⁻¹))⁻¹ := by
    have := mul_le_mul_left tail (le_of_lt (inv_pos hp))
    rw [mul_comm (η + -(natCast m)⁻¹) (natCast (T * L + 1)), ← mul_assoc, inv_mul (ne_of_gt hp), one_mul] at this
    rwa [mul_comm (natCast (1 + _))]
  have e1 := μ.open_event _ (beaten_open (halfShape L T) M (familyWindow L S P Q (natCast (n0 + n1 + 1))⁻¹) ζ hc)
  have e2 := μ.open_event _ (beaten_open (halfShape L T) M (familyWindow L S P Q (natCast (n0 + n1 + 1))⁻¹) ζ
    ((energy_continuous (K := K) (T * L + 1)).scale (OrderedField.lt_trans _ _ _ hmp hη)))
  have e3 := μ.open_event _ (less_open ((energy_continuous (K := K) (T * L + 1)).scale ha) (partEnergy_continuous (T * L + 1) (keptSet L S P Q)))
  have s1 := μ.split e1 e3
  have s2 := μ.mono (μ.inter2 e1 e3) e3 fun x h => h.2
  have s3 := μ.mono (μ.inter2 e1 (μ.compl_event _ e3)) e2 fun x h => by
    obtain ⟨⟨Y, ν, n0, n1, hF, ht⟩, h2⟩ := h
    refine ⟨Y, ν, n0, n1, hF, lt_of_lt_of_le ht ?_⟩
    rcases le_total (partEnergy (T * L + 1) (keptSet L S P Q) x) ((η + -(natCast m)⁻¹) * energy (T * L + 1) x) with h3 | h3
    · exact nonneg_comb (sub_nonneg h3) (by simp only [c, keptEnergy]; cring)
    · rcases h3 with h3 | h3
      · exact absurd h3 h2
      · right; simp only [c, keptEnergy]; rw [← h3]; cring
  rw [s1] at hA
  exact pos_comb (add_pos_of_pos_of_nonneg (sub_pos hA) (add_nonneg (add_nonneg (sub_nonneg s2) (sub_nonneg s3)) (sub_nonneg tail2))) (by cring)

end
end STliFT
