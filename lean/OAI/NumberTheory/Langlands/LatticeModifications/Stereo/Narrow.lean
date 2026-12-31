module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Cement
import OAI.NumberTheory.Langlands.ObsBasic
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Currency image on an FG cylinder
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stereo
open Almanac Supply
open scoped Ac

section

variable {K : Ac.{0}} [Tensor K] (W : WireSys K)

lemma convey {X} (p : W.pred X) {Y A B} :
    W.map (tInterchange ..).hom
        (W.ten.cyl (Y ⊗ₒ B) (W.ten.cyl A p)) =
      W.ten.cyl (A ⊗ₒ B) (W.ten.cyl Y p) := by
  let e :=
    (tAssoc A Y B).symm.trans <|
      ((tBraid A Y).tensor (.refl B)).trans (tAssoc ..)
  change W.map ((tAssoc ..).hom ≫ₐ X ◁ₐ e.hom ≫ₐ (tAssoc ..).inv) _ = _
  rw [W.map_seq, W.map_seq,W.ten.cyl_assoc,W.ten.cyl_iso,
    ← W.ten.cyl_assoc p Y, ← W.map_seq, IsoA.hom_inv,W.map_aid]

lemma toOp_lib {X Y Z : K} (p : W.pred X) (f : Mor (X ⊗ₒ Y) Z) (h : f.IsIso)
    {T : WireSys K.op} (s : W.op.Spec T) :
    s.sp (W.toOp _ (W.map f (W.ten.cyl Y p))) =
      T.map (Book.reverse f) (T.ten.cyl Y.op (s.sp (W.toOp _ p))) := by
  rw [W.toOp_map,W.toOp_cyl,Book.reverse,dite_eq_left h]
  erw [← s.sp_cyl]
  refine (congrArg s.sp (W.op.map_inv h.iso.op _).symm).trans ?_
  exact SpMap.sp_map_iso (S := W.op.toPP) (T := T.toPP)
    s.toSpMap h.iso.op.symm _

lemma blend {α : Type} (a b : Book K α) {X Y Z} (p : W.pred (a.v X))
    (h : (b.mul X Y Z).IsIso) :
    W.map ((a.tensor b).mul X Y Z) (W.ten.cyl ((a.tensor b).v Y)
        (W.ten.cyl (b.v X) p)) =
      W.ten.cyl (b.v Z) (W.map (a.mul X Y Z) (W.ten.cyl (a.v Y) p)) := by
  unfold Book.tensor
  rw [W.map_seq,convey]
  exact W.ten.map_cyl _ h.iso _

end

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {g : Foundry B S} {s : g.Shop}
  [GenericKit.{0}] {o : Outpost B}

namespace Sight

variable (z : Sight s o.sys) (x y : Tokens)

abbrev side : Sight s o.sys := { z with A := x }

abbrev crate : Shipment := z.split (z.side x) (z.side y)
abbrev earns := z.combo (z.side x) (z.side y)
abbrev coinMul := g.lib.mul (z.side x).w (z.side y).w z.w
abbrev port := z.shot.port.sys

lemma narrow (r : g.Ready) (h : (z.crate x y).Sound)
    (a : (z.side x).cut) :
    z.shot.port.tag (z.faint (z.seal (z.earns x y a ⊤))) =
      z.port.map (z.coinMul x y)
        (z.port.ten.cyl (z.side y).shot.coin
          (z.shot.port.tag ((z.side x).faint ((z.side x).seal a)))) := by
  have ea : z.earns x y a ⊤ =
      o.sys.map ((B.lib S).mul (z.side x).w (z.side y).w z.w)
        (o.sys.ten.cyl (B.wire S (z.side y).w) a) := by
    unfold earns combo Shipment.actual Shipment.freight
    rw [TensorPP.rect_top]
    rfl
  have i := (r.ribbon z.w).mul_iso h Finset.Subset.rfl
  have j := (r.library z.w).mul_iso h Finset.Subset.rfl
  refine ((blend z.port (B.lib S).op g.ribbon
    ((z.x.special z.v).sp (o.sys.toOp _ a)) i).trans ?_).symm
  rw [ea]
  exact congrArg (z.port.ten.cyl (g.ribbon.v z.w))
    (toOp_lib o.sys a _ j (z.x.special z.v)).symm

lemma alloc (r : g.Ready) (h : (z.crate x y).Sound)
    (a : (z.side x).cut) (b : (z.side y).cut) :
    z.earns x y a b = z.earns y x b a := by
  let f := (B.lib S).mul
  have e : f (z.side x).w (z.side y).w z.w =
      (tBraid ..).hom ≫ₐ f (z.side y).w (z.side x).w z.w :=
    (r.library z.w).braid h Finset.Subset.rfl
  change o.sys.map (f _ _ _) (o.sys.ten.rect a b) = _
  erw [e,o.sys.map_seq,TensorPP.braid_rect]
  rfl

end Sight
end OAI.NumberTheory.Langlands.LatticeModifications.Stereo
