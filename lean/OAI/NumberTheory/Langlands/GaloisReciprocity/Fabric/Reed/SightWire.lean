module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.DL
import OAI.NumberTheory.Langlands.PP.IsoMore

/-!
# Sight along wires
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas}
  (r : Reed A) (z : T.Z) (d : ℝ) {X Y : B.R.N}

theorem sight_iso (m : Motif T X) (e : IsoA X Y) :
    r.sight z d (m.map id ((duo T).map e.hom)) = (r.diag z d).map e.hom (r.sight z d m) := by
  let w := r.diag z d
  have g := r.good z d
  induction m with
  | red p x =>
    rw [Stencil.map, sight_red,sight_red,PP.map_sup]
    have a : w.mark (p z) Y = w.map e.hom (w.mark (p z) X) := by
      refine le_antisymm ?_ ((w.mark _).stable _)
      rw [← w.map_inv_le_iff e,w.map_inv_hom]
      exact (w.mark _).stable _
    refine congrArg₂ (· ⊔ ·) a (le_antisymm ?_ (g.inc _ le_rfl))
    rw [← (r.diag z d).map_inv_le_iff e,(r.diag z d).map_inv_hom]
    exact g.inc _ ((duo T).map_inv_hom e _).le
  | join s t hs ht => rw [Stencil.map,sight_join,sight_join,hs,ht,PP.map_sup]
  | meet s t hs ht => rw [Stencil.map,sight_meet,sight_meet,hs,ht,PP.map_hom_inf]

theorem sight_cyl (m : Motif T X) (Y) :
    r.sight z d (m.map id ((duo T).ten.cyl Y)) = (r.diag z d).ten.cyl Y (r.sight z d m) := by
  have g := r.good z d
  induction m with
  | red p x =>
    rw [Stencil.map,sight_red,sight_red,TensorPP.cyl_sup,g.sp_cyl,g.cyl_mark]; rfl
  | join s t hs ht => rw [Stencil.map,sight_join,sight_join,hs,ht,TensorPP.cyl_sup]
  | meet s t hs ht => rw [Stencil.map,sight_meet,sight_meet,hs,ht,TensorPP.cyl_inf]

theorem sight_lcyl (X) (m : Motif T Y) :
    r.sight z d (m.map id ((duo T).ten.lcyl X)) = (r.diag z d).ten.lcyl X (r.sight z d m) := by
  have h : m.map id ((duo T).ten.lcyl X) =
      (m.map id ((duo T).ten.cyl X)).map id ((duo T).map (tBraid Y X).hom) := by
    induction m with
    | red => rfl
    | join s t hs ht => exact congrArg₂ Stencil.join hs ht
    | meet s t hs ht => exact congrArg₂ Stencil.meet hs ht
  rw [h,sight_iso,sight_cyl]
  rfl

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
