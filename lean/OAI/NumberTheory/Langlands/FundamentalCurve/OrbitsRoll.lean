module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Thin
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
import OAI.NumberTheory.Langlands.WireSys.SubRightAct.ScalesDegree.Translate
import OAI.NumberTheory.Langlands.FundamentalCurve.PointBasic

/-! Lifting available translations and compatibility with full-level ones. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level WireClass

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {W : WireClass B.R} {U : B.R.wires.Sub}

local notation "J" => W.horiz U false
local notation "F" => T.D.sub.horiz false
local notation "A" => W.within_all

variable [ResolutionAPI false]

namespace Carriage

variable (D : Carriage T W U)

theorem rolls_fixed {g} (hg : g ∈ D.H) :
    W.Rolls T U (1,g) (.id _) := by
  intro X y
  obtain ⟨p,rfl⟩ := (W.valid_horiz U).full y
  rw [BasedTMap.id_toBasedAddMap, BasedAddMap.id_cut,(W.valid_horiz U).realize_cut]
  exact (D.fixed hg _ p.property).symm

variable [B.Valid] [T.Valid] [TowerCompletionAPI] [BasedLiftAPI false]
    {z : T.Z}

include D in
theorem roll (h : W.Available T U z) : ∃ i, W.Rolls T U z i := by
  let r := (W.restrict T.D.sub).incl.comp
    (W.restrictEmb ((T.D.action.act z).comp (WireSys.Sub.inclusion D.sub)))
  have re {X} (p : (W.restrict U).sys.pred X) :
      r p = T.D.eval z (X := W.toN X) p.val :=
    (T.D.eval_incl z (WireSys.Sub.inclusion D.sub (W.unwrap p))).symm
  let f := (W.restrict U).lift r fun p => (re p).symm ▸ h p.val p.property
  have v := W.valid_horiz U
  obtain ⟨i,k,-⟩ := v.lift v le_rfl f (a := z.scale) (by
    intro X p _
    change (W.ofN X).d (r p) = _
    rw [re]
    exact T.complete.scales z (D.sub (X := W.toN X) p.property))
  refine ⟨i, fun {X} y => ?_⟩
  obtain ⟨p,rfl⟩ := v.full y
  rw [k p, v.realize_cut, v.realize_cut]
  exact re p

abbrev RailMap (T : Tower B) (W : WireClass B.R) (U : B.R.wires.Sub) :=
  BasedMap (W.horiz U false).F (W.within_all.pull (T.D.sub.horiz false).F)

variable [BasedUniqueAPI] {i : BasedTMap (W.horiz U false).F (W.horiz U false).F}
    {j : RailMap T W U} (k : W.within_all.Includes D.sub j)

include k

theorem square (h : W.Rolls T U z i) :
    Nonempty ((i.seq j.toBasedTMap).Iso
      (j.toBasedTMap.seq ((A).pullT (T.D.translate false z)))) := by
  apply iso_of_cut
  intro X p
  erw [BasedTMap.seq_toBasedAddMap,BasedAddMap.seq_cut,
    BasedTMap.seq_toBasedAddMap,BasedAddMap.seq_cut,k p]
  have v := W.valid_horiz U
  obtain ⟨q,e⟩ := v.full (i.cut ((J).cut p))
  have rq := h ((J).cut p)
  rw [← e,v.realize_cut,v.realize_cut] at rq
  erw [← e,k q]
  have w := WireClass.all.valid_horiz T.D.sub
  have t := T.complete.scales.translate_lifts w z ((A).up D.sub p)
  refine Eq.trans ?_ t.symm
  apply congrArg (F).cut
  exact T.D.sub.incl.injective
    (rq.trans (T.D.eval_incl z ((A).up D.sub p)))

variable [HaveSpectrum]

omit [TowerCompletionAPI] [BasedLiftAPI false] in
theorem q_restrict (x : T.D.Spec) : D.q x = x.restrict j.toMap := by
  obtain ⟨y,rfl⟩ := (full (T := T)).structured.lift (F).realize.toMap x
  erw [D.commute]
  ext X
  exact (y.iso (k.commutes.some.c.app X)).symm

theorem q_actPoint (h : W.Rolls T U z i) (x : T.D.Spec) (X) :
    D.q (T.D.actPoint z x) X = D.q x (i.c X) := by
  rw [D.q_restrict k, D.q_restrict k, Point.restrict_apply]
  exact ((full (T := T)).structured.acts z x _).trans
    (x.iso ((D.square k h).some.c.app X)).symm

omit k in
theorem coords (h : W.Rolls T U z i) (x X) : D.act z x X = x (i.c X) := by
  obtain ⟨j,k⟩ := W.within_all.inclusion D.sub
  exact (D.q_actPoint k h _ X).trans
    (congrArg (fun y : W.spec U => y (i.c X)) (D.surj x).choose_spec)

omit k in
theorem act_q_roll (h : W.Rolls T U z i) (x) :
    D.act z (D.q x) = D.q (T.D.actPoint z x) := by
  obtain ⟨j,k⟩ := W.within_all.inclusion D.sub
  ext X
  rw [D.coords h, D.q_actPoint k h]

end Carriage
end OAI.NumberTheory.Langlands.FundamentalCurve
