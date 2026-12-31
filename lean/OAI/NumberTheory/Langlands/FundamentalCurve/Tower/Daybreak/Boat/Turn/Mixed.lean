module

public import OAI.NumberTheory.Langlands.Steady
public import OAI.NumberTheory.Langlands.OrbitsRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.HaveMixed
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Shelter
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.LevelExtra
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactPt.CompactHigh
import OAI.NumberTheory.Langlands.FundamentalCurve.CompactDates
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-!
From mixed overlap to the charge bound, at each date separately.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat

open Level TimeGroup _root_.Filter _root_.Topology ArithmeticIntersections
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} [T.Valid] [SecondCountableTopology T.K]

namespace Turn

variable {X Y : B.R.NG}
variable [B.Valid] [HaveSpectrum] (t : Turn T X Y)

abbrev proj : (roof T).CompactPt → (lie t.q).CompactPt :=
  restrictCompactPt t.prov.below

omit [HaveSpectrum] in
theorem kernel_inside [HaveUnaryTape] (E : Profile t.q.G) :
    (lie t.q).D.sub.mem (X := t.m.bare) (t.m.l.kernel t.m.w E) := by
  erw [← t.m.works.onWires.incl_kernel ⟨t.m.w, t.m.hw⟩ E]
  exact (t.m.works.kernel _ _).2

variable [HaveUnaryTape]

abbrev mark (E : Profile t.q.G) : (roof T).unary.pred t.m.bare :=
  ⟨_, (quotientPoints t.prov.below).le (t.kernel_inside E)⟩

abbrev fan (E : Profile t.q.G) : (roof T).unary.pred t.m.wire :=
  (roof T).unary.ten.cyl t.m.V (t.mark E)

theorem incl_fan (E : Profile t.q.G) :
    (roof T).D.sub.incl (t.fan E) = t.m.kernel E := by
  rw [Mill.kernel, Sb.tensor_top]
  exact B.R.wires_cyl ((roof T).D.sub.incl (t.mark E)) t.m.V

variable [HaveMixed] [RankQuotients.{0}] [(roof T).CompactReadLaws] (χ y : (roof T).CompactPt)


theorem tan_mark (E : Profile t.q.G) :
    (roof T).D.sub.incl (χ.residue (t.mark E)) =
      (lie t.q).tanKernel (t.proj χ).pt t.m.l t.m.w E := by
  erw [χ.incl_residue, tanKernel_eq_wsp _ _ _ _ _ t.m.neutral]
  exact (wsp_restrictPt t.prov.below χ.pt (t.kernel_inside E)).symm

set_option backward.isDefEq.respectTransparency.types false in
theorem two_marks (hl : χ.label = y.label) {d} (hd : 0 ≤ d) :
    gap ⊤ ((χ.mixed y d true).sp (t.mark t.main) ⊔
      (χ.mixed y d false).sp (t.mark t.back)) ≤
    t.m.t.mult * (t.main.crossing t.back).fiber (t.proj χ) (t.proj y) := by
  have label : (t.proj χ).label = y.label := (label_restrictCompactPt _ χ).trans hl
  have law := (lie t.q).mixedLaw t.m.works _ y.eval (t.proj χ) label
  rw [← restrict_compactPt t.prov.below, y.compactPt_eval] at law
  have size : t.main.mass + t.back.mass ≤ t.m.w := by
    rw [t.cost]
    unfold main back
    cases t.aim
    · exact (add_comm ..).le
    · exact le_rfl
  refine le_trans ?_ (law.bound size hd)
  have e := y.overlap_glass d (t.mark t.main) (χ.residue (t.mark t.back))
  erw [t.tan_mark] at e
  exact e.ge


variable [(roof T).Day]

set_option backward.isDefEq.respectTransparency.types false in
theorem two_fans (hl : χ.label = y.label) {d} (hd : 0 ≤ d) :
    gap ⊤ ((χ.mixed y d true).sp (t.fan t.main) ⊔
      (χ.mixed y d false).sp (t.fan t.back)) ≤
    t.m.mult * (t.main.crossing t.back).fiber (t.proj χ) (t.proj y) := by
  let V := (roof T).house t.m.V
  unfold fan
  have rhs : t.m.mult = t.m.t.mult * (roof T).unary.mass V := by rw [house_mass, wires_size];rfl
  erw [χ.mixed_cyl, χ.mixed_cyl, ← (y.read d).ten.cyl_sup, gap, top_inf_eq,
    ← (y.read d).ten.cyl_top V, (y.good_read d).rk_cyl, (y.good_read d).rk_cyl,
    ← sub_mul, rhs, mul_right_comm t.m.t.mult]
  have h := t.two_marks χ y hl hd
  rw [gap, top_inf_eq] at h
  exact mul_le_mul_of_nonneg_right h ((roof T).unary.rk_nonneg _)

variable [(roof T).CoreScores]

theorem charge_bound (hl : χ.label = y.label) {d} (hd : 0 ≤ d) :
    gap ⊤ ((y.read d).ran ((y.read d).seq
      ((χ.mixed y d (!t.aim)).sp ((roof T).panel t.i))
      ((χ.mixed y d t.aim).sp ((roof T).panel t.p)))) ≤
    t.m.mult * (t.main.crossing t.back).fiber (t.proj χ) (t.proj y) := by
  refine (χ.mixed_invoice y _ _ t.prov.into.firm t.prov.onto.firm hd).trans ?_
  refine le_trans ?_ (t.two_fans χ y hl hd)
  have i : (roof T).unary.ran ((roof T).panel t.i) = t.fan t.C := by
    apply (roof T).D.sub.incl.injective
    rw [panel_ran t.prov.into.firm.strict.rat, t.prov.into.image, t.incl_fan]
  have p : (roof T).unary.ker ((roof T).panel t.p) = t.fan t.A := by
    apply (roof T).D.sub.incl.injective
    rw [panel_ker t.prov.onto.firm.strict.rat, t.prov.onto.ker, t.incl_fan]
  rw [i, p]
  unfold main back
  cases t.aim
  · exact le_rfl
  · rw [sup_comm]
    exact le_rfl

abbrev charge (d) :=
  gap ⊤ ((y.read d).ran ((y.read d).seq
    ((χ.mixed y d (!t.aim)).sp ((roof T).panel t.i))
    ((χ.mixed y d t.aim).sp ((roof T).panel t.p))))

open _root_.MeasureTheory

theorem integral_charge_le {d : (roof T).CompactPt → ℝ} (hd : 0 ≤ d)
    (hi : Integrable (fun z => t.charge χ z (d z)) ((roof T).compactLaw χ.label)) :
    (∫ z, t.charge χ z (d z) ∂((roof T).compactLaw χ.label)) ≤ t.quote := by
  let μ := (roof T).compactLaw χ.label
  let f := (t.main.crossing t.back).fiber (t.proj χ)
  have hm : AEMeasurable t.proj μ := (continuous_restrictCompactPt _).aemeasurable
  have mp : μ.map t.proj = (lie t.q).compactLaw (t.proj χ).label := by
    rw [proj, label_restrictCompactPt]
    exact map_restrictCompactPt ..
  have hf : Integrable f (μ.map t.proj) := by rw [mp]; exact (t.proj χ).integrable_fiber _
  have base : t.quote = ∫ z, t.m.mult * f (t.proj z) ∂μ := by
    rw [integral_const_mul, ← integral_map hm hf.aestronglyMeasurable, mp]
    exact congrArg _ ((t.proj χ).integral_fiber _).symm
  rw [base]
  apply integral_mono_ae hi ((hf.comp_aemeasurable hm).const_mul _)
  filter_upwards [(roof T).ae_compactLaw χ.label] with z hz
  exact t.charge_bound χ z hz.symm (hd z)

end Turn
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Daybreak.Boat
