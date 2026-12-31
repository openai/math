module

public import OAI.NumberTheory.Langlands.AG.Eye
public import OAI.NumberTheory.Langlands.LatticeModifications.Residual

/-! API: bed on raw atlas and special stages. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R}

class Shape.BedAPI (S : Shape R) : Prop where
  raw (l : ℕ) [NeZero l] : (S.gd l).Bed (S.overhead l)

lemma Shape.bed (S : Shape R) [S.BedAPI] (l : ℕ) [NeZero l] :
    (S.gd l).Bed (S.overhead l) :=
  BedAPI.raw l

lemma Reframe.Equivariant.actor_cart {X Y : Space R.k} {q : X ⟶ S.inputs} {r : Y ⟶ S.inputs}
    {l} {P : Reframe l q} {Q : Reframe l r} {f : X ⟶ Y} (e : P.Equivariant Q f) :
    Cup.Cart e.map := by
  refine isPullback_of_app rfl ?_ ?_
  · intro A a b h h'
    have ha : Actor.lower le_rfl a.actor = Actor.lower le_rfl b.actor :=
      congrArg Arrow.actor h
    exact Arrow.ext h' ((Actor.lower_refl _).symm.trans (ha.trans (Actor.lower_refl _)))
  · intro A a x h
    change a.src = f.app x at h
    refine ⟨⟨x,a.actor,?_⟩, Arrow.ext h.symm (Actor.lower_refl _), rfl⟩
    rw [← e.inputs, ← h]
    exact a.fits

lemma Special.bed [ChartDimAPI R.k] [S.BedAPI] {O : Layer S} [NeZero O.level]
    (X : Special O) (hx : Charted X.space) :
    X.gd.Bed (S.overhead O.level) :=
  (S.bed _).lift hx X.equivariant_base.actor_cart

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
