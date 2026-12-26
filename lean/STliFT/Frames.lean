import STliFT.Order
/-!
# Section 4: the family of windows and the weights in each frame

The index `i ≥ 1` of the block `q ≥ 1` at the position `j ∈ {1, …, L}` is `(q - 1) L + j`. The index
zero has block 0 and position `L`. So `i + L = q L + j` in all cases.
-/
namespace STliFT
open CRing Cx OrderedField
variable {K : Type} [OrderedField K]

/-- Length `T L + 1`, hop `L`, width `2 L`. -/
def halfShape (L T : Nat) : Shape := ⟨T * L + 1, L, 2 * L⟩

/-- Exponent of the new weight `a_j` of Section 4. -/
def expNew (S : Nat → Bool) (P : Nat) (j : Nat) : Nat :=
  if S j then 2 else if j = P then 0 else 20

/-- Exponent of the old weight `b_j` of Section 4. -/
def expOld (S : Nat → Bool) (P Q : Nat) (j : Nat) : Nat :=
  if S j then 6 else if j = P then 20 else if j = Q then 5 else 20

/-- The window `w(t)` of Section 4, `w[L - j] = a_j` and `w[2L - j] = b_j`. -/
def familyWindow (L : Nat) (S : Nat → Bool) (P Q : Nat) (t : K) : Nat → Cx K := fun k =>
  ofReal (t ^ (if k < L then expNew S P (L - k) else expOld S P Q (2 * L - k)))

/-- The hypotheses of Section 4 on `L`, `T`, `S`, `P`, `Q`: every distance `0, …, L - 1` occurs in
`S ⊆ {1, …, L}`, and `P`, `Q` and a third position are not in `S`. -/
structure Admissible (L T : Nat) (S : Nat → Bool) (P Q : Nat) : Prop where
  hop : 1 ≤ L
  blocks : 4 ≤ T
  sub : ∀ j, S j = true → 1 ≤ j ∧ j ≤ L
  diff : ∀ d, d < L → ∃ i, S i = true ∧ S (i + d) = true
  P_range : 1 ≤ P ∧ P ≤ L
  Q_range : 1 ≤ Q ∧ Q ≤ L
  P_notin : S P = false
  Q_notin : S Q = false
  distinct : P ≠ Q
  third : ∃ R, 1 ≤ R ∧ R ≤ L ∧ S R = false ∧ R ≠ P ∧ R ≠ Q

/-- Block of an index. -/
def blk (L i : Nat) : Nat := (i + L - 1) / L
/-- Position of an index in its block, from 1 to `L`. -/
def loc (L i : Nat) : Nat := (i + L - 1) % L + 1

/-- The set `J`: indices with position in `S ∪ {P, Q}`. It contains the index zero, whose
position is `L ∈ S`. -/
def keptSet (L : Nat) (S : Nat → Bool) (P Q : Nat) (i : Nat) : Bool :=
  S (loc L i) || loc L i == P || loc L i == Q

/-- The set `F`: zero, the copies of `P` and the last copy of `Q`. -/
def fixedSet (L T P Q : Nat) (i : Nat) : Bool :=
  i == 0 || loc L i == P || (loc L i == Q && blk L i == T)

/-- `i` has block `q` and position `j`. -/
def At (L i q j : Nat) : Prop := i + L = q * L + j ∧ 1 ≤ j ∧ j ≤ L

theorem at_self {L : Nat} (hL : 1 ≤ L) (i : Nat) : At L i (blk L i) (loc L i) := by
  have h1 := Nat.div_add_mod (i + L - 1) L
  have h2 := Nat.mod_lt (i + L - 1) (show L > 0 by omega)
  rw [Nat.mul_comm] at h1
  unfold At blk loc
  omega

theorem At.unique {L i q j q' j' : Nat} (h : At L i q j) (h' : At L i q' j') : q = q' ∧ j = j' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  have : q = q' := by
    rcases Nat.lt_trichotomy q q' with h | h | h
    · have := Nat.mul_le_mul_right L h; rw [Nat.succ_mul] at this; omega
    · exact h
    · have := Nat.mul_le_mul_right L h; rw [Nat.succ_mul] at this; omega
  subst this; omega

theorem At.eq {L i i' q j : Nat} (h : At L i q j) (h' : At L i' q j) : i = i' := by
  unfold At at h h'; omega

theorem At.mono {L i i' q j q' j' : Nat} (h : At L i q j) (h' : At L i' q' j') (hi : i ≤ i') : q ≤ q' := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨h1', h2', h3'⟩ := h'
  rcases Nat.lt_or_ge q' q with h | h
  · have := Nat.mul_le_mul_right L h; rw [Nat.succ_mul] at this; omega
  · exact h

theorem At.block_le {L T i q j : Nat} (h : At L i q j) (hi : i < T * L + 1) : q ≤ T := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases Nat.lt_or_ge T q with h | h
  · have := Nat.mul_le_mul_right L h; rw [Nat.succ_mul] at this; omega
  · exact h

theorem halfShape_frames {L : Nat} (hL : 1 ≤ L) (T : Nat) : (halfShape L T).frames = T + 2 := by
  unfold Shape.frames halfShape; dsimp only
  apply Nat.div_eq_of_lt_le
  · rw [Nat.add_mul]; omega
  · rw [Nat.add_mul, Nat.add_mul]; omega

theorem frame_at {L T : Nat} {S : Nat → Bool} {P Q : Nat} (t : K) {i q j : Nat} (h : At L i q j) (r : Nat) :
    frame (halfShape L T) (familyWindow L S P Q t) r i =
      if r = q then ofReal (t ^ expNew S P j) else if r = q + 1 then ofReal (t ^ expOld S P Q j) else 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold frame halfShape familyWindow; dsimp only
  by_cases a : r = q
  · subst a
    rw [if_pos rfl, if_pos (by omega), if_pos (by omega), show L - (r * L - i) = j by omega]
  · by_cases b : r = q + 1
    · subst b
      have : (q + 1) * L = q * L + L := Nat.succ_mul q L
      rw [if_neg a, if_pos rfl, if_pos (by omega), if_neg (by omega), show 2 * L - ((q + 1) * L - i) = j by omega]
    · rw [if_neg a, if_neg b, if_neg]
      rcases Nat.lt_or_ge r q with c | c
      · have := Nat.mul_le_mul_right L c; rw [Nat.succ_mul] at this; omega
      · have := Nat.mul_le_mul_right L (show q + 2 ≤ r by omega); rw [Nat.add_mul] at this; omega

theorem exp_other {S : Nat → Bool} {P Q j : Nat} (h : S j = false) (h1 : j ≠ P) (h2 : j ≠ Q) :
    expNew S P j = 20 ∧ expOld S P Q j = 20 := by
  unfold expNew expOld; simp [h, h1, h2]
theorem exp_S {S : Nat → Bool} {P Q j : Nat} (h : S j = true) : expNew S P j = 2 ∧ expOld S P Q j = 6 := by
  unfold expNew expOld; simp [h]
theorem exp_P {S : Nat → Bool} {P Q : Nat} (h : S P = false) : expNew S P P = 0 ∧ expOld S P Q P = 20 := by
  unfold expNew expOld; simp [h]
theorem exp_Q {S : Nat → Bool} {P Q : Nat} (h : S Q = false) (h1 : P ≠ Q) : expNew S P Q = 20 ∧ expOld S P Q Q = 5 := by
  unfold expNew expOld; simp [h, Ne.symm h1]

section
variable {L T : Nat} {S : Nat → Bool} {P Q : Nat} (A : Admissible L T S P Q)
include A

theorem last_mem : S L = true := by
  obtain ⟨i, h1, h2⟩ := A.diff (L - 1) (by have := A.hop; omega)
  have a := (A.sub i h1).1
  have b := (A.sub _ h2).2
  have := A.hop
  rwa [show i + (L - 1) = L by omega] at h2

theorem at_zero : At L 0 0 L := by have := A.hop; unfold At; omega

theorem kept_iff {i q j : Nat} (h : At L i q j) : keptSet L S P Q i = false ↔ (S j = false ∧ j ≠ P ∧ j ≠ Q) := by
  have e := ((at_self A.hop i).unique h).2
  unfold keptSet; rw [e]; simp [and_assoc]

theorem fixed_cases {i q j : Nat} (h : At L i q j) (hf : fixedSet L T P Q i = true) :
    (q = 0 ∧ j = L) ∨ j = P ∨ (j = Q ∧ q = T) := by
  obtain ⟨e1, e2⟩ := (at_self A.hop i).unique h
  unfold fixedSet at hf; rw [e1, e2] at hf
  simp at hf
  rcases hf with (rfl | hf) | hf
  · left; have := (at_zero A).unique h; exact ⟨this.1.symm, this.2.symm⟩
  · exact Or.inr (Or.inl hf)
  · exact Or.inr (Or.inr hf)

theorem not_fixed {i q j : Nat} (h : At L i q j) (hf : fixedSet L T P Q i = false) :
    q ≠ 0 ∧ j ≠ P ∧ ¬ (j = Q ∧ q = T) := by
  obtain ⟨e1, e2⟩ := (at_self A.hop i).unique h
  unfold fixedSet at hf; rw [e1, e2] at hf
  simp at hf
  refine ⟨?_, hf.1.2, fun h => hf.2 h.1 h.2⟩
  rintro rfl
  apply hf.1.1
  obtain ⟨h1, h2, h3⟩ := h
  omega

theorem fixed_kept (i : Nat) (h : fixedSet L T P Q i = true) : keptSet L S P Q i = true := by
  have hi := at_self A.hop i
  cases hk : keptSet L S P Q i
  · exfalso
    obtain ⟨h1, h2, h3⟩ := (kept_iff A hi).1 hk
    rcases fixed_cases A hi h with ⟨_, e⟩ | e | ⟨e, _⟩
    · rw [e, last_mem A] at h1; cases h1
    · exact h2 e
    · exact h3 e
  · rfl

/-- The exponent of the weight of position `j` of block `q` in frame `r`, for `r ∈ {q, q + 1}`. -/
theorem diag_order {i q j r : Nat} (h : At L i q j) (hi : i < T * L + 1) (hf : fixedSet L T P Q i = false) :
    (r = q → 0 < r ∧ r ≤ T ∧ 2 ≤ expNew S P j) ∧ (r = q + 1 → 0 < r ∧ 2 ≤ expOld S P Q j ∧ (r = T + 1 → 6 ≤ expOld S P Q j)) := by
  obtain ⟨h1, h2, h3⟩ := not_fixed A h hf
  have hq := h.block_le hi
  cases hS : S j
  · by_cases hQ : j = Q
    · subst hQ
      obtain ⟨q1, q2⟩ := exp_Q (S := S) (P := P) hS (Ne.symm h2)
      rw [q1, q2]
      have : q ≠ T := fun e => h3 ⟨rfl, e⟩
      omega
    · obtain ⟨e1, e2⟩ := exp_other hS h2 hQ
      rw [e1, e2]; omega
  · obtain ⟨e1, e2⟩ := exp_S (P := P) (Q := Q) hS
    rw [e1, e2]; omega

/-- For two distinct indices in `F` the weights in a common frame have total order at least 20, except
for the pair of index zero and the first copy of `P` in frame 1. -/
theorem pair_order {i i' q j q' j' r : Nat} (h : At L i q j) (h' : At L i' q' j') (hi : i < i')
    (hi' : i' < T * L + 1)
    (hf : (keptSet L S P Q i = false ∨ keptSet L S P Q i' = false) ∨
      (fixedSet L T P Q i = true ∧ fixedSet L T P Q i' = true)) {a b : Nat}
    (ha : (r = q ∧ a = expNew S P j) ∨ (r = q + 1 ∧ a = expOld S P Q j))
    (hb : (r = q' ∧ b = expNew S P j') ∨ (r = q' + 1 ∧ b = expOld S P Q j')) :
    6 ≤ a + b ∧ (2 ≤ r → 20 ≤ a + b) := by
  have hq' := h'.block_le hi'
  have hq := h.mono h' (Nat.le_of_lt hi)
  rcases hf with (hf | hf) | ⟨hf, hf'⟩
  · obtain ⟨h1, h2, h3⟩ := (kept_iff A h).1 hf
    obtain ⟨e1, e2⟩ := exp_other h1 h2 h3
    rw [e1, e2] at ha; omega
  · obtain ⟨h1, h2, h3⟩ := (kept_iff A h').1 hf
    obtain ⟨e1, e2⟩ := exp_other h1 h2 h3
    rw [e1, e2] at hb; omega
  · obtain ⟨p1, p2⟩ := exp_P (Q := Q) A.P_notin
    obtain ⟨q1, q2⟩ := exp_Q A.Q_notin A.distinct
    obtain ⟨l1, l2⟩ := exp_S (P := P) (Q := Q) (last_mem A)
    have hne : ¬ (q = q' ∧ j = j') := by
      rintro ⟨rfl, rfl⟩; have := h.eq h'; omega
    have z' : ¬ (q' = 0 ∧ j' = L) := by
      rintro ⟨rfl, rfl⟩; have := h'.eq (at_zero A); omega
    rcases fixed_cases A h hf with ⟨rfl, rfl⟩ | rfl | ⟨rfl, rfl⟩
    · rw [l1, l2] at ha
      rcases fixed_cases A h' hf' with h0 | rfl | ⟨rfl, rfl⟩
      · exact absurd h0 z'
      · rw [p1, p2] at hb
        by_cases h0 : q' = 0
        · subst h0; obtain ⟨u1, u2, u3⟩ := h'; omega
        · omega
      · rw [q1, q2] at hb; have := A.blocks; omega
    · rw [p1, p2] at ha
      rcases fixed_cases A h' hf' with h0 | rfl | ⟨rfl, rfl⟩
      · exact absurd h0 z'
      · rw [p1, p2] at hb; omega
      · rw [q1, q2] at hb; omega
    · rw [q1, q2] at ha
      rcases fixed_cases A h' hf' with h0 | rfl | ⟨rfl, rfl⟩
      · exact absurd h0 z'
      · rw [p1, p2] at hb; omega
      · rw [q1, q2] at hb; omega

/-- The indices whose position is the third omission are not in `J`. -/
theorem kept_proper : ∃ i, i < T * L + 1 ∧ keptSet L S P Q i = false := by
  obtain ⟨R, h1, h2, h3, h4, h5⟩ := A.third
  have hT := Nat.mul_le_mul_right L (show 1 ≤ T by have := A.blocks; omega)
  refine ⟨R, by omega, (kept_iff A (q := 1) (j := R) ?_).2 ⟨h3, h4, h5⟩⟩
  unfold At; omega

end
end STliFT
