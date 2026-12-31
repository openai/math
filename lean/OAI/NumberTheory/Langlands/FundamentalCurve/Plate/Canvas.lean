module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Model
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.WindowFlat.Affine
import OAI.NumberTheory.Langlands.FundamentalCurve.Plate.Density
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Chart.ChartLemma
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Mean.MeanRMK

/-!
# Models from parallel-flats charts
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Plate

open MeasureTheory Filter Topology

universe u v

open LocalLaw

variable {X : Type u} [Lattice X] [Ranked X] (S : Shifts X)
variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : E → X)

private theorem linear (z : E → ℝ) (h0 : z 0 = 0)
    (h : ∀ (t : Fraction) x y,
      z ((1 - t.val) • x + t.val • y) = (1 - t.val) * z x + t.val * z y) :
    IsLinearMap ℝ z := by
  have add x y : z (x + y) = z x + z y := by
    let t : Fraction := ⟨1 / 2, by constructor <;> norm_num⟩
    have e := h t x y
    have e' := h t 0 (x + y)
    rw [smul_zero, zero_add, smul_add, h0] at e'
    rw [show 1 - t.val = t.val by norm_num [t]] at e
    rw [e] at e'
    dsimp only [t] at e'
    linarith
  refine ⟨add, fun a x => ?_⟩
  change _ = a * z x
  have frac : z (Int.fract a • x) = Int.fract a * z x := by
    rcases (Int.fract_nonneg a).eq_or_lt with e | e
    · rw [← e, zero_smul, h0, zero_mul]
    simpa [h0] using h ⟨_, e, Int.fract_lt_one _⟩ 0 x
  let g : E →+ ℝ := ⟨⟨z, h0⟩, add⟩
  rw [← Int.floor_add_fract a, add_smul, add, frac, add_mul, Int.cast_smul_eq_zsmul]
  rw [show z (⌊a⌋ • x) = ⌊a⌋ • z x from map_zsmul g _ x, zsmul_eq_mul]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private def pay (p q : Word E) (s : ℝ) (w : E → ℝ) :=
  max (q.read w - p.read w - s) 0

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem pay_cont (p q : Word E) (s : ℝ) :
    Continuous (pay p q s) :=
  ((q.continuous.sub p.continuous).sub continuous_const).max continuous_const

private theorem compact_model {K : Type*} [TopologicalSpace K] [T2Space K] [CompactSpace K]
    (m : Mean K) (z : K → E → ℝ) (cz : Continuous z)
    (lin : ∀ k, IsLinearMap ℝ (z k)) (inj : Function.Injective z)
    (call : ∀ (p q : Word E) (s : ℝ), gap (S.move (q.eval S F) (-s)) (p.eval S F) =
      m.expect (fun k => pay p q s (z k))) :
    ∃ μ, Model S F μ := by
  borelize K
  obtain ⟨ν, prob, reg, int⟩ := m.exists_rmk
  have hz : AEMeasurable z ν := (Measurable.of_eval fun v =>
    ((continuous_apply v).comp cz).measurable).aemeasurable
  have lr : LinearRead (ν.map z) := by
    refine ⟨(Measure.isProbabilityMeasure_map_iff hz).mpr inferInstance, fun x y => ?_, fun a x => ?_⟩
    · refine (ae_map_iff hz (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr ?_
      exact .of_forall fun k => (lin k).map_add x y
    · refine (ae_map_iff hz (measurableSet_eq_fun (by fun_prop) (by fun_prop))).mpr ?_
      exact .of_forall fun k => (lin k).map_smul a x
  refine ⟨_, lr, fun p => ?_, fun p q s => ?_,
    density ν cz inj (fun k => (lin k).map_smul) lr.zero⟩
  · obtain ⟨c, hc⟩ := isCompact_univ.exists_bound_of_continuousOn
      ((p.continuous.comp cz).continuousOn)
    exact ⟨p.measurable, c, (ae_map_iff hz (measurableSet_le p.measurable.norm
      measurable_const)).mpr (.of_forall fun k => hc k trivial)⟩
  · have meas : Measurable (pay p q s) :=
      ((q.measurable.sub p.measurable).sub_const _).max measurable_const
    exact (call p q s).trans (((integral_map hz meas.aestronglyMeasurable).trans
      (int _ ((pay_cont ..).comp cz))).symm)

public theorem canvas [Window X] (move : ∀ x r, S.move x r = roll r x)
    (flat : WindowFlat F) : ∃ μ, Model S F μ := by
  obtain ⟨W, C, h⟩ := flat.chart
  choose v hv using h
  let z (w : W.space) (x : E) := v x w
  have cz : Continuous z := continuous_pi fun x => C.continuous (hv x)
  have lin w : IsLinearMap ℝ (z w) := by
    refine linear _ (congrFun ((C.eq_iff (hv 0) C.base).mp rfl) w) (fun t x y => ?_)
    exact C.reads_blend (t := t) (hv x) (hv y) (by rw [← flat]; exact hv _) w
  have word (p : Word E) : C.reads (p.eval S F) (fun w => p.read (z w)) := by
    induction p with
    | flat => exact hv _
    | shift p r hp =>
      rw [Word.eval, move]
      exact C.shift hp r
    | sup p q hp hq => exact C.sup hp hq
    | inf p q hp hq => exact C.inf hp hq

  let u := Set.rangeFactorization z
  have cu : Continuous u := cz.subtype_mk _
  have : CompactSpace (Set.range z) := isCompact_iff_compactSpace.mp (isCompact_range cz)
  apply compact_model S F (W.mean.map u cu) _ continuous_subtype_val _ Subtype.val_injective
  · intro p q s
    rw [W.mean.expect_map u cu ((pay_cont p q s).comp' continuous_subtype_val),
      move, C.gap_eq (C.shift (word q) (-s)) (word p)]
    refine W.mean.congr fun w => ?_
    change _ = max (q.read (z w) - p.read (z w) - s) _
    rw [← sub_eq_add_neg, sub_right_comm]
  · rintro ⟨_, w, rfl⟩
    exact lin w

end OAI.NumberTheory.Langlands.FundamentalCurve.Plate
