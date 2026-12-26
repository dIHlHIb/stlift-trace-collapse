import RelRoots.Reals

/-! Infima by approximating a nonempty nonnegative set on finer meshes.
Author dIHlHIb. AI-assisted work without human review. -/
namespace RelRoots
open OField CRing AbsField

private theorem near (P : Real → Prop) (non : ∀ x, P x → 0 ≤ x)
    {δ : Real} (_pos : 0 < δ) (n : Nat) (h : ∃ x, P x ∧ x < nc n * δ) :
    ∃ x, P x ∧ ∀ y, P y → x < y + δ := by
  induction n with
  | zero =>
    obtain ⟨x,hx,lt⟩ := h
    rw [nc,zero_mul] at lt
    exact False.elim (lt (non x hx))
  | succ n ih =>
    by_cases e : ∃ y, P y ∧ y < nc n * δ
    · exact ih e
    obtain ⟨x,hx,lt⟩ := h
    refine ⟨x,hx,fun y hy => ?_⟩
    have lower : nc n * δ ≤ y := not_lt.mp fun k => e ⟨y,hy,k⟩
    rw [nc,add_mul, one_mul] at lt
    exact lt_of_lt_of_le lt (add_le _ _ _ lower)

/-- An infimum characterized by every strict upper cut. -/
theorem lower_cut (P : Real → Prop) (non : ∀ x, P x → 0 ≤ x) (ok : ∃ x, P x)
    (d : Nat → Real) (dp : ∀ n, 0 < d n)
    (small : ∀ ε : Real, 0 < ε → ∃ N, ∀ n, N ≤ n → d n < ε) :
    ∃ v : Real, ∀ c, v < c ↔ ∃ x, P x ∧ x < c := by
  obtain ⟨x,hx⟩ := ok
  have pick (n : Nat) : ∃ x, P x ∧ ∀ y, P y → x < y + d n := by
    obtain ⟨k,hk⟩ := arch' (a := x) (dp n)
    exact near P non (dp n) k ⟨x,hx,hk⟩
  let s := fun n => Classical.choose (pick n)
  have data (n : Nat) : P (s n) ∧ ∀ y, P y → s n < y + d n :=
    Classical.choose_spec (pick n)
  have cau : Cau s := by
    intro e he
    obtain ⟨N,hN⟩ := small e he
    have lt (m n : Nat) (hm : N ≤ m) : s m - s n < e := by
      apply lt_trans _ (hN m hm)
      exact lt_of (sub_pos ((data m).2 (s n) (data n).1)) (by cring)
    refine ⟨N, fun m n hm hn => abs_lt (lt m n hm) ?_⟩
    rw [show -(s m - s n) = s n - s m by cring]
    exact lt n m hn
  obtain ⟨v,lim⟩ := Real.complete s cau
  refine ⟨v,fun c => ⟨fun vc => ?_,?_⟩⟩
  · obtain ⟨N,l⟩ := lim _ (sub_pos vc)
    exact ⟨s N,(data N).1,lt_of (sub_pos (abs_lt_left (l N (Nat.le_refl N)))) (by cring)⟩
  · rintro ⟨y,hy,yc⟩
    obtain ⟨e,he,eq⟩ := exists_half (sub_pos yc)
    obtain ⟨N,l⟩ := lim _ he
    obtain ⟨M,k⟩ := small _ he
    let n := N+M
    have a := abs_lt_right (l n (by unfold n; omega))
    have b := k n (by unfold n; omega)
    have w := (data n).2 y hy
    have g := add_pos (sub_pos a) (add_nonneg (sub_nonneg (le_of_lt b)) (sub_nonneg (le_of_lt w)))
    exact lt_of g (by rw [show c-v = (c-y)+(y-v) by cring, ← eq]; cring)

end RelRoots
