module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Kit
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Witness
public import OAI.NumberTheory.Langlands.FundamentalCurve.CriterionAPI

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-!
# Fledged lofts via optimizer criterion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac Workshop
open ArithmeticIntersections FundamentalCurve

variable [Kit] {B : Base} [B.Valid] {T : Tower B} [House T] {A : T.Atlas} [A.Valid] [A.Unit]
  (r : Reed A) [r.Valid] [r.Stamped] [r.Leak r] [(drain A).NeBot] {X : B.R.N}

open Filter Topology Arith Bundle

variable [ActiveTapeAPI] [KernelAPI] [PenaltyAPI] [CriterionAPI]

omit [PenaltyAPI] [CriterionAPI] in
theorem tall {x : r.Pan X} (hx : r.Ready x) : r.e.Tall A x.sb := by
  obtain ⟨q,p,h⟩ := hx
  intro ε hε
  refine Eventually.frequently ?_
  filter_upwards [eventually_ge_atTop p.mass, eventually_gt_atTop 0] with w hw hw'
  let v : NNReal := ⟨w, hw'.le⟩
  refine ⟨hw'.le,drain A,inferInstance,drain_le A hw',_,r.watches (w := v) h hw',?_⟩
  rw [Tower.Atlas.Unit.mult, one_mul, r.stamp_chi (w := v) h.fits hw]
  exact le_add_of_nonneg_right hε.le

omit [PenaltyAPI] in
theorem hn_range {x : r.Pan X} (hx : r.Ready x) (t : ℝ) :
    x.bundle.degree.hn.ge t ∈ Set.range r.M.cut ∧ x.bundle.degree.hn.gt t ∈ Set.range r.M.cut := by
  have high : r.e.Tall A ((r.M.bundle X).shadow x.form) := by rw [x.shadow_form]; exact r.tall hx
  have k := CriterionAPI.keeps x.form_le high
  have l := k.charged_extremals [] (by simp [CutTilt.Uses]) t
  rw [CutTilt.charges_nil, add_zero] at l
  have d : x.bundle.degree = x.form.rep.degree :=
    Degree.ext fun z => (x.bundle.d_form z).symm
  rw [d]
  exact l

theorem fledge : r.Fledged where
  upper hx _ hw := by
    obtain ⟨q,p,h⟩ := hx
    rw [r.bud_capacity]
    exact r.rk_stamp_le h hw
  ge hx t := (r.hn_range hx t).1
  gt hx t := (r.hn_range hx t).2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
