module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.SubStage
public import OAI.NumberTheory.Langlands.ResolutionRegular
public import OAI.NumberTheory.Langlands.WireSys.Action
public import OAI.NumberTheory.Langlands.ArithmeticIntersectionsResolutionLift
import OAI.NumberTheory.Langlands.ResolutionLift

/-!
# Restricted horizontal stages
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith WireSys
open scoped Ac

variable {R : Arith} [R.NeutralTensor] (W : WireClass R) {U : R.wires.Sub}

def cutEquiv (X : W.N) :
    (W.restrict U).sys.pred X ≃ᵢ U.sys.pred (W.toN X) :=
  ⟨⟨W.unwrap,W.wrap,fun _ => rfl,fun _ => rfl⟩,fun _ _ => rfl⟩

theorem regular (h : U.Regular) : (W.arithModel U).Regular := by
  refine ⟨h.coherent,⟨fun X => ?_⟩,fun X => ?_,?_⟩
  · have := h.complete
    exact (W.cutEquiv X).completeSpace_iff.mpr inferInstance
  · have k := (h.dense (W.toN X)).preimage (W.cutEquiv X).toHomeomorph.isOpenMap
    exact k
  · intro X J x
    have e := h.optimized (J.map (fun p => (p.1,W.unwrap p.2))) x
    simp only [ArithModel.tiltSup,List.map_map] at e
    refine e.trans ?_
    rw [← (W.cutEquiv X).toEquiv.iSup_comp]
    rfl

theorem stage_of_good {c} (h : (W.horiz U c).Good c) : (W.stage U c).Valid c :=
  ⟨h.generates,h.cutExact,h.coherent,h.complete⟩

theorem horiz_valid (U : R.wires.Sub) (c) [ResolutionAPI c]
    (hc : c = true → R.FormComplete) : (W.horiz U c).Valid c :=
  ResolutionAPI.valid _ hc

theorem horiz_good (h : U.Regular) (c) [ResolutionAPI c] [RegularResolutionAPI]
    (hc : c = true → R.FormComplete) : (W.horiz U c).Good c :=
  (W.regular h).good (W.horiz_valid U c hc)

theorem mem_realize {c} (h : (W.horiz U c).Valid c) {X} (p : ((W.stage U c).F.bundle X).Cut) :
    U.mem (X := W.toN X) ((W.stage U c).realize.cut p) := by
  obtain ⟨q,rfl⟩ := h.full p
  exact h.realize_cut q ▸ q.property

theorem hasCut_iff {c} (h : (W.horiz U c).Valid c) {X} {p : (W.ofN X).Cut} :
    (W.stage U c).HasCut p ↔ U.mem (X := W.toN X) p := by
  constructor
  · rintro ⟨p,rfl⟩
    exact W.mem_realize h p
  · exact fun hp => ⟨_,h.realize_cut ⟨p,hp⟩⟩

variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
    {c : Bool} [BasedLiftAPI c]

theorem translate_scaled (h : (W.horiz D.sub c).Valid c) (hs : D.ScalesDegree) (z : TimeGroup G) :
    (W.horiz D.sub c).ScaledLift (W.horiz D.sub c).toArithModel
      (W.restrictEmb (D.action.act z)) (W.translate D c z) := by
  apply ArithModel.liftEnd_spec_of_exists
  obtain ⟨m,hm,a⟩ := h.lift h le_rfl (W.restrictEmb (D.action.act z))
    (a := TimeGroup.scale z) (fun {X} p _ => by
      have e := hs z (D.sub.incl_mem (W.unwrap p))
      rw [D.eval_incl] at e
      exact e)
  exact ⟨m,hm,_,TimeGroup.scale_pos z,a⟩

theorem translate_realize (h : (W.horiz D.sub c).Valid c) (hs : D.ScalesDegree) (z : TimeGroup G)
    {X} (p : ((W.stage D.sub c).F.bundle X).Cut) :
    (W.stage D.sub c).realize.cut ((W.translate D c z).cut p) =
      D.eval z (X := W.toN X) ((W.stage D.sub c).realize.cut p) := by
  obtain ⟨q,rfl⟩ := h.full p
  rw [(W.translate_scaled h hs z).1]
  erw [h.realize_cut, h.realize_cut]
  exact (D.eval_incl z (W.unwrap q)).symm

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
