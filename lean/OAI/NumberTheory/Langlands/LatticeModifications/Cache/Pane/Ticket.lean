module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Stamp

/-! Vouchers are precisely pairs of positive panel stamps. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type}

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj tw
  Rees.Aisle.glance panel seedPanel

variable (t : Trolley h M) (z : h.Hull M)

abbrev castY : Gilt t ⥤ Row M h.Y.Obj := panel (sill t) z.S

def closeY (a : Gilt t) : (castY t z).obj a ≅ sample t z a :=
  plate (sill t) z.S a

attribute [local irreducible] plate
-- endpoint compatibility requires definally the two-tier evaluation.

lemma close_square {a b : Gilt t} (g : Shift a b) :
    ((castY t z).map g.hom).src ≫ (closeY t z b).hom.src =
      (closeY t z a).hom.src ≫ track t z g :=
  shift_square h.tX.gen t.HotX z.S g.hom

attribute [local irreducible] closeY Perch.Hull.cross

variable [GeneralizedBooleanAlgebra M]

lemma stamp_iff :
    Nonempty (t.Voucher z) ↔ Nonempty (StampY t z.S) ∧
      ∀ q : Tint t, Nonempty (StampX q (z.T q.val)) := by
  rw [← label_iff]
  constructor
  · rintro ⟨l⟩
    exact ⟨⟨{
      letY := fun a => backY (l.y a) (closeY t z a)
      move := fun g => (l.rides g).back (close_square t z g)
    }⟩, fun q => ⟨l.x q⟩⟩
  · rintro ⟨⟨s⟩,b⟩
    exact ⟨{
      y := fun a => backY (s.letY a) (closeY t z a).symm
      rides := fun g => (s.move g).back (inverse_square
        (Row.srcIso (closeY t z _)) (Row.srcIso (closeY t z _)) (close_square t z g))
      x := fun q => (b q).some
    }⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
