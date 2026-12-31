module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Columns

/-!
# Sparse placement creating new rows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow

open Cardinal

variable {I J : Type} {T : Type*}

namespace Place

/-- A countable family of fresh positions avoiding a small set, and a placement of
all old positions to their complement, moving just a countable set. -/
theorem sparse_fresh [Countable J] {κ : Cardinal} (hκ : ℵ₀ ≤ κ)
    (a : I → T) (ha : ∀ t, κ ≤ #{i | a i = t}) (D : Set I) (hD : #D < κ) (b : J → T) :
    ∃ (f : Place b a) (p : Place a a) (S : Set I), S.Countable ∧ Disjoint S D ∧
      (∀ j, f j ∈ S) ∧ (∀ i ∉ S, p i = i) ∧ ∀ i j, p i ≠ f j := by
  classical
  obtain ⟨g,hg⟩ := exists_avoiding (fun j : J × ℕ => b j.1) a hκ
    (mk_le_aleph0.trans hκ) ha D hD
  let f : Place b a := ⟨⟨fun j => g (j,0), fun _ _ h =>
    congrArg Prod.fst (g.injective h)⟩, fun j => g.label (j,0)⟩
  let S := Set.range g
  let p (i : I) := if hi : i ∈ S then g (hi.choose.1, hi.choose.2+1) else i
  have step j n : p (g (j,n)) = g (j,n+1) := by
    have h : g (j,n) ∈ S := ⟨_,rfl⟩
    unfold p
    rw [dite_eq_left h, g.injective h.choose_spec]
  have fix i (hi : i ∉ S) : p i = i := dite_eq_right hi
  have inj : Function.Injective p := by
    intro i l h
    by_cases hi : i ∈ S
    · obtain ⟨⟨j,n⟩,rfl⟩ := hi
      rw [step] at h
      by_cases hl : l ∈ S
      · obtain ⟨⟨k,m⟩,rfl⟩ := hl
        rw [step] at h
        obtain ⟨rfl,hh⟩ := Prod.mk.inj (g.injective h)
        rw [Nat.succ.inj hh]
      · rw [fix _ hl] at h
        exact (hl ⟨_,h⟩).elim
    · rw [fix _ hi] at h
      by_cases hl : l ∈ S
      · obtain ⟨⟨k,m⟩,rfl⟩ := hl
        rw [step] at h
        exact (hi ⟨_,h.symm⟩).elim
      · exact h.trans (fix _ hl)
  have lab i : a (p i) = a i := by
    by_cases hi : i ∈ S
    · obtain ⟨⟨j,n⟩,rfl⟩ := hi
      rw [step, g.label, g.label]
    · rw [fix _ hi]
  refine ⟨f, ⟨⟨p,inj⟩,lab⟩, S, Set.countable_range g, ?_, fun _ => ⟨_,rfl⟩, fix, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨j,rfl⟩
    exact hg j
  · intro i j h
    change p i = g (j,0) at h
    by_cases hi : i ∈ S
    · obtain ⟨⟨k,m⟩,rfl⟩ := hi
      rw [step] at h
      cases g.injective h
    · rw [fix _ hi] at h
      exact hi ⟨_,h.symm⟩
