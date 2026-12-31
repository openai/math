module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Whirl

/-! # Rotation of tester articles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory DG Test

set_option backward.isDefEq.lazyProjDelta false

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} (S : Test ι) (C : DGCat.{0})

abbrev restrict := spin C S.embed

variable {S}

/-- Article rotation. -/
abbrev turn (u : S.Up S) := spin C u.lift

lemma mark_functor (m : S.Push) :
    (m.mark C).h = turn C m.move :=
  Strict.enh_h (m.core.T.pre C)

/-- The turn acts strictly on packets and carries the actual marker arrow. -/
def Follows (m : S.Push) : Prop :=
  ∃ (β : (lin S.Packet).eta ⟶ m.move.lin), Expression m β ∧
    ∃ i : turn C m.move ⋙ restrict S C ≅ restrict S C ⋙ spin C m.move.lin,
      ∀ X, (restrict S C).map (ray m.core.s X) ≫ i.hom.app X =
        ray β ((restrict S C).obj X)

variable [PushLaw]

lemma turn_whirl (u : S.Up S) :
    Nonempty (turn C u ⋙ restrict S C ≅ restrict S C ⋙ spin C u.lin) :=
  (PushLaw.avatar u).map (whirlIso S.embed)

lemma follows (m : S.Push) : Follows C m := by
  obtain ⟨i,β,b,h⟩ := PushLaw.core m
  refine ⟨β,b,whirlIso S.embed i,fun X => ?_⟩
  have h := (Aligned.of_eq h).trans (aligned_left _ _)
  exact whirlIso_back S.embed i h X

lemma mark_ray (m : S.Push) (X) :
    (m.mark C).arrow X = ray m.core.s X :=
  m.arrow_mark C X

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
