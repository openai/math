module

public import OAI.NumberTheory.Transcendence.Geo.Betti.ZigOps
public import OAI.NumberTheory.Transcendence.Geo.Betti.Integrator

/-!
# Cell compatibility for integrators

If a global cochain and a class in constant sheaf cohomology agree
via the unit into the integrable sheaf complex, the singular cochain
class corresponding to the latter via the zigzag must agree on test
simplices with integration.
-/

@[expose] public section
noncomputable section
open CategoryTheory CategoryTheory.Functor

namespace OAI.NumberTheory.Transcendence.Betti.Test

open Cx (NatX)

variable {J : Type*} [Category* J] (X : Cell J) (F : J ⥤ Test)
    (R : Type) [AddCommGroup R]

abbrev inclTrans : F ⟶ F ⋙ forget ⋙ singular := whiskerLeft F unit

def inclPull : NatX (via (F ⋙ forget) R) (F.op ⋙ cochains R) :=
  .ofNatTrans (whiskerRight (NatTrans.op (inclTrans F)) (cochains R))

lemma qiso_inclPull (h : ∀ j, (F.obj j).Good) : (X.cohNat (inclPull F R)).Qiso :=
  X.qiso_cohNat fun j => (h (X.X j)).qiso_incl

variable {X F R} {i : ℤ}

lemma theoryIncl_id (y : X.HSh (F ⋙ forget) R i) :
    (X.cohNat (.ofNatTrans (whiskerRight (NatTrans.op (inclTrans F)) (sheafTheory R)))).H i y =
      y := by
  have e : NatX.ofNatTrans (whiskerRight (NatTrans.op (inclTrans F)) (sheafTheory R)) =
      NatX.id (F.op ⋙ sheafTheory R) :=
    NatX.ext fun j => (Betti.sheafTheory R).map_id (Opposite.op (TopCat.of (F.obj j.unop)))
  erw [e, Cell.cohNat_id, Cx.Hom.id_H]
  rfl

lemma zig_incl {x : X.HS (F ⋙ forget) R i} {y : X.HSh (F ⋙ forget) R i}
    (hxy : Cell.Zig x y) :
    (X.cohNat ((toMiddle R).whisker F.op)).H i ((X.cohNat (inclPull F R)).H i x) =
      (X.cohNat ((constToMiddle R).whisker F.op)).H i y := by
  rw [← theoryIncl_id y]
  exact (Cell.cohNat_H_whisker (inclTrans F) (toMiddle R) x).symm.trans
    ((congrArg _ hxy).trans (Cell.cohNat_H_whisker (inclTrans F) (constToMiddle R) y))

namespace Integrator

variable {A : Coeffs (sites.pre F)} {u : ((constants R).pre F).Hom A}
    {m : NatX A.globalCx (F.op ⋙ cochains R)}

lemma bridge_unit (h : Integrator u m) (y : X.HSh (F ⋙ forget) R i) :
    (X.cohNat h.bridge).H i (u.hcell X i y) =
      (X.cohNat ((constToMiddle R).whisker F.op)).H i y := by
  erw [← h.right, X.cohNat_comp, Cx.Hom.comp_H]; rfl

lemma zig (h : Integrator u m) {x : X.HS (F ⋙ forget) R i} {y : X.HSh (F ⋙ forget) R i}
    (hxy : Cell.Zig x y) {z : (X.coh A.globalCx).H i}
    (e : (X.cohNat A.intoRsections).H i z = u.hcell X i y) :
    (X.cohNat m).H i z = (X.cohNat (inclPull F R)).H i x :=
  (X.qiso_cohNat (f := (toMiddle R).whisker F.op)
      (fun _ => (h.good _).qiso_toMiddle) i).1
    ((X.cohNat_H_square h.left i z).symm.trans
      ((congrArg ((X.cohNat h.bridge).H i) e).trans
        ((h.bridge_unit y).trans (zig_incl hxy).symm)))

lemma pre (h : Integrator u m) {K : Type*} [Category* K] (L : K ⥤ J) :
    Integrator (F := L ⋙ F) (A := A.pre L) (u.pre L) (m.whisker L.op) where
  good k := h.good (L.obj k)
  soft k := h.soft (L.obj k)
  germ_zero k := h.germ_zero (L.obj k)
  aug k := h.aug (L.obj k)

end Integrator
end OAI.NumberTheory.Transcendence.Betti.Test
