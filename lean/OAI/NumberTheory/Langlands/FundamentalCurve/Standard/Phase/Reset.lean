module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Rig
public import OAI.NumberTheory.Langlands.TensorTransformations

/-!
# A reset on a product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {C : Ac} [Tensor C]
    {F : TFun C R.B} {G : TFun C S.B}
    (m : BasedMap F G) (n : BasedTMap G G)

/-- Reset from n∘m to m. -/
structure Reset where
  key : TI (m.gT.seq n.gT) m.gT
  fits (X : C) : Patch (key.app (F.bundle X).gen).hom (n.giso X).hom
    (n.g.map (m.giso X).hom) (m.giso X).hom

variable {m n}
    {A Z : R.Bundle} {X : C}
    (r : Reset m n)

abbrev keyAt (r : Reset m n) (A : R.Bundle) := r.key.app A.gen

def Reset.Sends (r : Reset m n) (A : R.Bundle)
    (p q : Mor (m.bundle A).gen (m.bundle A).gen) :=
  Patch (keyAt r A).hom (keyAt r A).hom (n.g.map p) q

private def combine (r : Reset m n) (A Z : R.Bundle) :
    IsoA (n.g (((m.bundle A).tensor (m.bundle Z)).gen)) (((m.bundle A).tensor (m.bundle Z)).gen) :=
  (n.gT.mul _ _).symm.trans ((keyAt r A).tensor (keyAt r Z))

private lemma tie : Patch (combine r A Z).hom (keyAt r (A.tensor Z)).hom
    (n.g.map (knot m.toTMap A Z).hom) (knot m.toTMap A Z).hom := by
  rw [knot_hom]
  let t := n.gT.mul (m.g A.gen) (m.g Z.gen)
  apply t.hom_isIso.cancel_left.mp
  erw [← Mor.seq_assoc t.hom,combine,IsoA.trans_hom,IsoA.symm_hom,Mor.seq_assoc t.inv,
    t.hom_inv_seq]
  exact r.key.mul A.gen Z.gen

variable (i : IsoA (A.tensor Z).gen (F.bundle X).gen)

private lemma tied :
    Patch (combine r A Z).hom (n.giso X).hom (n.g.map (rig m i).hom) (rig m i).hom := by
  have h : Patch (keyAt r (A.tensor Z)).hom (keyAt r (F.bundle X)).hom
      (n.g.map (m.g.map i.hom)) (m.g.map i.hom) :=
    r.key.natural i.hom
  simp only [rig,IsoA.trans_hom,AF.map_seq]
  exact (tie _).seq (h.seq (r.fits X))

lemma shot_pad {p q} (h : r.Sends A p q) :
    n.arrow (stroke (rig m i) (rig m i) (p ▷ₐ (m.bundle Z).gen)) =
      stroke (rig m i) (rig m i) (q ▷ₐ (m.bundle Z).gen) := by
  have f := stitch (rig m i) (rig m i)
  have k : Patch (combine r A Z).hom (combine r A Z).hom
      (n.g.map (p ▷ₐ (m.bundle Z).gen)) (q ▷ₐ (m.bundle Z).gen) := by
    let t := n.gT.mul (m.g A.gen) (m.g Z.gen)
    have a : Patch t.hom t.hom (n.g.map p ⊗ₐ n.g.map (aid (m.bundle Z).gen))
        (n.g.map (p ▷ₐ (m.bundle Z).gen)) := n.gT.mul_nat p (aid _)
    erw [AF.map_aid] at a
    exact a.rev.down (Patch.tensor h (Patch.id _))
  exact (stitch (n.giso X) (n.giso X) _).mono (k.far (a := n.g.iso (rig m i))
    (tied r i).flip (tied r i).flip ((f _).map n.g) (f _))

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
