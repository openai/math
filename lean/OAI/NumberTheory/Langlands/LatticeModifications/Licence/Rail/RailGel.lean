module

public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail.RailEye
public import OAI.NumberTheory.Langlands.LatticeModifications.Licence.Watch.Tread
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera

/-! # Watch restriction is enhanced -/

@[expose] public section

noncomputable section



-- Control defeq costs of iterated composites
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail

open _root_.CategoryTheory Functor DG Pair.Illum Gear
variable {ι : Type} {S T : Test ι} (r : Rail S T) (C : DGCat.{0})

theorem pane_strict (x : S.Packet) :
    (S.atPacket C x).comp (r.pull C) = T.atPacket C (r.f.obj x) := by
  have e : T.gen.obj (r.f.obj x) = r.F.ob (S.gen.obj x) :=
    congrArg (·.obj x) r.gen.symm
  unfold Test.atPacket
  rw [e]
  exact Shape.Hom.vert_pull r.F.barMap C _

private theorem gelStrict {A B : DGCat.{0}} (F : Strict A B) :
    (ofMap (DMap.mk F.enh)).Gel (ofStrict F)
      (DMap.hMk _ ≪≫ eqToIso F.enh_h) := by
  refine ⟨DMap.mkRepIso _,Iso.ext ?_⟩
  exact Category.id_comp _

variable {C} [Stable C] [Fintype ι] {d : ι → ℕ} {M : Metal}
    {G : Graph} {R : Roll G T.Packet M.C.Obj}
    {p : (ι → ℂ) → Price C.triCat} {g : G.Rep C.Obj}
    (w : Watch d M R p g)
    [Gels]

theorem followGel : (ofMap (r.follow w)).Gel
    ((ofMap w.view).seq (ofStrict (r.pull M.C))) (r.followIso w) :=
  (Gels.hComp _ _).trans ((gelStrict _).pre (ofMap _))


set_option backward.isDefEq.respectTransparency.types false in
theorem vistaGel [Probe.ComparisonAPI] {V} (b : Charter d T M V) (x : S.Packet) :
    ((r.back w b).gear x).Gel (w.gear (r.f.obj x)) (r.vista w b x) := by
  let k := ofStrict (S.atPacket M.C x)
  have l := (slideRight _ _ _).mp ((r.followGel w).post k)
  have h : ((ofStrict (r.pull M.C)).seq k).Gel
      (ofStrict (T.atPacket M.C (r.f.obj x))) (eqToIso (r.pane_pt M.C x)) :=
    Gels.frozen ((Strict.comp_enh ..).symm.trans
      (congrArg (·.enh) (r.pane_strict M.C x))) _
  convert! l.trans (h.pre (ofMap w.view)) using 1
  apply Iso.ext
  apply NatTrans.ext
  funext X
  simp only [vista,panel,isoWhiskerRight_hom,isoWhiskerLeft_hom,Iso.trans_hom,
    whiskerRight_app, NatTrans.comp_app, evaluation_obj_map,
    whiskerLeft_app,eqToIso,eqToHom_app]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Licence.Rail
