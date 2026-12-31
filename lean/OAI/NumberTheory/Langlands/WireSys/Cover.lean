module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Tariff
public import OAI.NumberTheory.Langlands.WireSys.Continuation
public import OAI.NumberTheory.Langlands.Cover
import OAI.NumberTheory.Langlands.WireSys.OfCategoryComplete
import OAI.NumberTheory.Langlands.WireSys.RightAct.ActTransport
import OAI.NumberTheory.Langlands.WireSys.MetricClosure

/-!
# A resolution inside the arithmetic tariff gives a horizontal cover
-/

namespace OAI.NumberTheory.Langlands.WireSys
open scoped Ac

section
variable {C : Ac} [Tensor C] {S T : WireSys C}
  {G : Type} [Monoid G] [TopologicalSpace G]

private theorem image_action (j : S.Emb T) {a : S.RightAct G} (ha : a.IsContinuous) :
    ∃ D : T.SubRightAct G, D.sub = j.range ∧ D.IsContinuous ∧
      ∀ g {X} (x : S.pred X), D.eval g (j x) = j (a.act g x) := by
  let r := j.rangeRestrict
  let k := r.inv j.rangeRestrict_surjective
  have h : a.Stable k.range := by
    intro g X y _
    exact r.inv_surjective _ _
  let D : T.SubRightAct G := ⟨j.range,a.along k h⟩
  refine ⟨D,rfl,ha.along k h, fun g X x => ?_⟩
  change D.eval _ (D.sub.incl (r x)) = _
  rw [D.eval_incl]
  have e := a.app_along k h g (r x)
  rw [show k (r x) = x from r.inv_app ..] at e
  rw [← e]
  exact (congrArg j.range.incl.app (r.app_inv _ _)).symm

end

section
variable {R : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} [R.NeutralTensor] [R.Coherent] [R.IsDense]
  (pr : R.Pricing) {S : WireSys R.N}

private theorem image_dense (j k : S.Emb R.wires)
    (h : ∀ {Y} (y : S.pred Y), pr.quoted.Sync j k 0 y) :
    j.range.CodesDense := by
  intro X x
  obtain ⟨y,rfl⟩ := j.rangeRestrict_surjective x
  refine Metric.mem_closure_iff.mpr (fun ε hε => ?_)
  obtain ⟨t,ht⟩ := (Metric.tendsto_nhds.mp (pr.quoted.tendsto_win (j y)) ε hε).exists
  obtain ⟨z,hz,_⟩ := h y (t + Real.log 2) (1/2) ⟨one_half_pos,(half_lt_self one_pos).le⟩
  rw [← hz] at ht
  refine ⟨j.rangeRestrict z, ?_, ?_⟩
  · change R.wireDeg (j z) ≠ ⊥
    rw [hz]
    exact R.wireDeg_win _ _ _
  · rw [dist_comm]
    exact ht

end


variable (B : Base) [B.R.NeutralTensor]

/-- Time action on the scalar system. -/
public noncomputable abbrev scalarFlow :
    B.D.sub.sys.RightAct (Multiplicative ℝ) :=
  B.D.action.comp (MonoidHom.inl ..)

variable {B} [B.R.Coherent] [B.R.IsDense]
  {G : Type} [Group G] [TopologicalSpace G] [IsCompactLie G]
  [MeasurableSpace G] [BorelSpace G]
  (pr : B.R.Pricing)
  {S : WireSys B.R.N} [S.Complete] {X : B.R.N} {f : B.D.sub.sys.Emb S}

private theorem shift_cell {C : Ac} [Tensor C] {T : WireSys C} {Y : C}
    (m : T.Label Y G) (g : G) (D : Set G) :
    (m.shift g).cell D = m.cell ((· * g) ⁻¹' D) := by
  by_cases h : MeasurableSet D
  · exact m.cell_map h
  · have k := mt (MeasurableEquiv.mulRight g).measurableSet_preimage.mp h
    rw [Meter.cell_not_meas _ h]
    exact (m.cell_not_meas k).symm


public theorem Resolution.exists_cover
    (res : Resolution (scalarFlow B) f X G) (hx : B.R.wires.mass X = 1)
    (j : S.Emb B.R.wires) (hj : j.comp f = B.D.sub.incl)
    (hs : ∀ z : TimeGroup G, ∀ {Y} (y : S.pred Y),
      pr.quoted.Sync j (j.comp (res.d.act z)) z.1.toAdd y) :
    ∃ D : B.R.wires.SubRightAct (TimeGroup G), D.sub = j.range ∧ _root_.OAI.NumberTheory.Langlands.FundamentalCurve.IsCover B D := by
  obtain ⟨D,hD,hc,he⟩ := image_action j res.cont
  have hi {Y} (x : B.D.sub.sys.pred Y) : j (f x) = B.D.sub.incl x :=
    congrArg (fun k => Emb.toHom k |>.app x) hj
  have hle : B.D.sub ≤ D.sub := by
    rw [hD]
    exact fun _ x hx => ⟨_,hi ⟨x,hx⟩⟩
  refine ⟨D,hD,?_,hc,?_,?_,?_,?_,?_⟩
  · rw [hD]; exact j.metricClosed_range.complete
  · refine le_antisymm ?_ ?_
    · intro Y x h
      obtain ⟨hx,hfix⟩ := D.fiber.mem_fix.mp h
      change D.sub.mem _ at hx
      rw [hD] at hx
      obtain ⟨y,rfl⟩ := hx
      have hr := res.invariants y (fun g => j.injective ((he (1,g) y).symm.trans
        (hfix g (Set.mem_univ _))))
      obtain ⟨z,rfl⟩ := hr
      exact hi z ▸ B.D.sub.incl_mem z

    · intro Y x h
      refine D.fiber.mem_fix.mpr ⟨hle h, fun g _ => ?_⟩
      let y : B.D.sub.sys.pred Y := ⟨x,h⟩
      change D.eval (1,g) (B.D.sub.incl y) = B.D.sub.incl y
      rw [← hi, he]
      exact congrArg (fun k => j ((Emb.toHom k).app y)) (res.fix g)
  · refine ⟨hle, ?_⟩
    intro z Y x h
    let y : B.D.sub.sys.pred Y := ⟨x,h⟩
    change B.D.eval (TimeGroup.scalar z) (B.D.sub.incl y) = D.eval z (B.D.sub.incl y)
    rw [B.D.eval_incl, ← hi, ← hi, he]
    exact congrArg (fun k => j ((Emb.toHom k).app y)) (res.over z).symm
  · intro z Y x h
    rw [hD] at h
    obtain ⟨y,rfl⟩ := h
    rw [he]
    exact B.R.wireDeg_scale (hs z y).fee_eq
  · rw [hD]
    exact image_dense pr j _ (hs 1)
  · refine ⟨X,j.label res.u,hx,by rw [hx]; norm_num,?_,?_⟩
    · change D.sub.HasLabel _
      rw [hD]
      exact fun d => ⟨res.u.cell d, rfl⟩
    · intro g d
      change D.eval (1,g) (j (res.u.cell d)) = j (res.u.cell _)
      rw [he, ← shift_cell, ← res.regular]
      rfl

end OAI.NumberTheory.Langlands.WireSys
