module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Twirl
public import Mathlib.Order.Filter.CountableInter

/-!
# Tiny covers

Tails are large enough to contain any given edge; they even give
a countably complete filter.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter

variable {I : Type}

structure Dust (M : Machine I) (_ : UFrame I) where
  box : Region M
  tiny : ∀ i, (M.bench i).S.Tiny (box i)

namespace Dust

variable {M : Machine I} {U : UFrame I}

instance : Preorder (Dust M U) where
  le d e := ∀ᶠ i in U.f, d.box i ≤ e.box i
  le_refl _ := .of_forall fun _ => le_rfl
  le_trans _ _ _ h h' := h.mp (h'.mono fun _ v u => u.trans v)

instance : Nonempty (Dust M U) :=
  ⟨⟨fun _ => ⊥, fun _ => Store.tiny_bot _⟩⟩

instance : IsDirectedOrder (Dust M U) where
  directed d e := ⟨⟨fun i => d.box i ⊔ e.box i,
      fun i => (d.tiny i).sup (e.tiny i)⟩,
    .of_forall fun _ => le_sup_left, .of_forall fun _ => le_sup_right⟩


theorem bound [U.CI] (d : ℕ → Dust M U) : ∃ e, ∀ n, d n ≤ e := by
  obtain ⟨g,hg⟩ := UFrame.CI.exists_tendsto U
  have tiny (i : I) (s : Finset ℕ) : (M.bench i).S.Tiny (s.sup fun n => (d n).box i) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sup_empty] using Store.tiny_bot (M.bench i).S
    | @insert n s _ ih =>
      rw [Finset.sup_insert]
      exact ((d n).tiny i).sup ih
  refine ⟨⟨_,fun i => tiny i (Finset.range (g i))⟩, fun n => ?_⟩
  exact (hg.eventually (eventually_gt_atTop n)).mono fun i h =>
    Finset.le_sup (f := fun n => (d n).box i) (Finset.mem_range.mpr h)

instance [U.CI] : CountableInterFilter (atTop (α := Dust M U)) := by
  constructor
  intro S hc h
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  obtain ⟨s,rfl⟩ := hc.exists_eq_range hne
  choose d hd using fun n => mem_atTop_sets.mp (h _ (Set.mem_range_self n))
  obtain ⟨e,he⟩ := bound d
  refine mem_atTop_sets.mpr ⟨e, fun v hv _ hx => ?_⟩
  obtain ⟨n,rfl⟩ := hx
  exact hd n v ((he n).trans hv)


theorem covers {a b} (f : Shoot M a b) (U : UFrame I) :
    ∀ᶠ d : Dust M U in atTop, ∀ᶠ i in U.f,
      (M.bench i).s.Supports (d.box i) (f.val i).arr := by
  choose r tiny supports using fun i => (M.bench i).s.exists_tiny (f.val i).arr
  refine (eventually_ge_atTop (⟨r,tiny⟩ : Dust M U)).mono fun d le => ?_
  exact (show ∀ᶠ i in U.f, r i ≤ d.box i from le).mono fun i => (supports i).mono

end Dust
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
