module

public import OAI.NumberTheory.Langlands.LocalSide
public import OAI.ArithmeticGeometry.Langlands.ArchKernel.ShiftLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.PicardHave
public import OAI.NumberTheory.Langlands.FundamentalCurve.WaveHave
import OAI.NumberTheory.Langlands.FundamentalCurve.Wave.SubBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WaveSymbol
import OAI.NumberTheory.Langlands.FiniteRule
import OAI.NumberTheory.Langlands.LocalChar.LocalCharArch
import OAI.NumberTheory.Langlands.UOpsOps
import OAI.NumberTheory.Langlands.LocalWeil.ArchKernelMap
import OAI.NumberTheory.Langlands.LocalWeil.ClassPolar
import OAI.NumberTheory.Langlands.LocalWeil.WeilFacts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Archimedean Picard kernel rule; punctured comparison assembly

Subtract the universal cutoff constant. This gives the symbol to order
two. (No need an explicit estimate at the singularity: positivity
ensures the probe is absolutely integrable.)
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LocalChar

open _root_.MeasureTheory LocalWeil Damping ArithmeticGeometry.Langlands.ArchKernel _root_.Filter _root_.Topology
open scoped ContDiff ComplexConjugate

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

private def pull (χ : LocalWeil K →ₜ* Circle) : LocalWeil K →ₜ* ℂ where
  toFun w := conj (χ w : ℂ)
  map_one' := by simp
  map_mul' := by intros; simp
  continuous_toFun := Complex.continuous_conj.comp
    (continuous_subtype_val.comp (map_continuous χ))

private def mark (χ : LocalWeil K →ₜ* Circle) : URep.Class (LocalWeil K) :=
  URep.Class.line (pull χ) (fun _ => (Complex.norm_conj _).trans (Circle.norm_coe _))

omit [IsArch K] in
private lemma mark_char (χ : LocalWeil K →ₜ* Circle) (w) :
    (mark χ).char w = conj (χ w : ℂ) :=
  URep.Class.char_line ..

private def side (h : ℝ → ℂ) (χ : LocalWeil K →ₜ* Circle) : ℂ :=
  herm (archHalf (mark χ).toParam.shifts) h

variable [ShiftLaw]

private lemma boxes {h : ℝ → ℂ} (ch : ContDiff ℝ ∞ h) (sh : HasCompactSupport h)
    (δ : ℕ → ℝ) (pos : ∀ n, 0 < δ n) (zero : Tendsto δ atTop (𝓝[>] 0)) :
    Cutoff (archLaw K) (fun n => {w | δ n < |clock K w|})
      (fun w => h (clock K w)) (side h) := by
  refine ⟨fun n χ => integrableOn_archLaw K (pos n) ch.continuous sh
    (continuous_subtype_val.comp (map_continuous χ)),
    fun n => absDegree K * (1 : ℂ) * (2 * normConst (δ n)) * h 0, fun χ => ?_⟩
  have t := ShiftLaw.full K (mark χ) h ch sh
  simp_rw [mark_char, starRingEnd_self_apply, map_one, Circle.coe_one] at t
  exact t.comp zero

omit [ShiftLaw] in
private lemma major {h : ℝ → ℂ} (ch : Continuous h) (sh : HasCompactSupport h) :
    ∃ u : ℝ → ℝ, (∀ x, ‖h x‖ ≤ u x) ∧ ContDiff ℝ ∞ u ∧ HasCompactSupport u := by
  obtain ⟨M, hM⟩ := sh.exists_bound_of_continuous ch
  obtain ⟨R, hR, s⟩ := sh.isCompact.isBounded.subset_closedBall_lt 0 0
  let f : ContDiffBump (0 : ℝ) := ⟨R,R+1,hR,by linarith⟩
  refine ⟨fun x => f x * M, fun x => ?_, f.contDiff.mul contDiff_const,
    f.hasCompactSupport.mul_right⟩
  dsimp only
  by_cases hx : h x = 0
  · rw [hx, norm_zero]
    exact mul_nonneg f.nonneg ((norm_nonneg _).trans (hM x))
  · rw [f.one_of_mem_closedBall (s (subset_tsupport h hx)), one_mul]
    exact hM x

private lemma symbolic {h : ℝ → ℂ} (ch : ContDiff ℝ ∞ h) (sh : HasCompactSupport h) :
    Symbol (archLaw K) (fun w => h (clock K w)) (side h) 2 := by
  obtain ⟨δ, anti, pos, lim⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have zero : Tendsto δ atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨lim, .of_forall pos⟩
  obtain ⟨u, hu, cu, su⟩ := major ch.continuous sh
  refine (boxes ch sh δ pos zero).symbol
    (ch.continuous.comp (continuous_clock K))
    (fun n => measurableSet_lt measurable_const (continuous_clock K).abs.measurable)
    (fun _ _ le _ hx => lt_of_le_of_lt (anti.antitone le) hx)
    ?_ (w := fun w => u (clock K w)) (fun w => hu _)
    (boxes (h := fun x => u x) (Complex.ofRealCLM.contDiff.comp cu) (su.comp_left (g := Complex.ofReal) (by simp)) δ pos zero)
  have null : (archLaw K) {w | clock K w = 0} = 0 := by
    have z := ac_clock_archLaw K (show volume ({0} : Set ℝ) = 0 by simp)
    rw [Measure.map_apply (continuous_clock K).measurable (measurableSet_singleton _)] at z
    exact z
  filter_upwards [show ∀ᵐ w ∂archLaw K, clock K w ≠ 0 from ae_iff.mpr (by simpa using null)]
    with w hw
  obtain ⟨n, hn⟩ := (lim.eventually (gt_mem_nhds (abs_pos.mpr hw))).exists
  exact Set.mem_iUnion.mpr ⟨n,hn⟩

variable (K) [MeasurableSpace K] [BorelSpace K]

theorem arch_rule : KernelRule K 2 halfArch := by
  intro h ch sh
  rw [← map_archLaw K]
  have agree (η : Kˣ →ₜ* Circle) :
      herm (halfArch (PontryaginDual.toUnits η)) h =
      side h (η.comp (classArith K)) := by
    let χ : LocalChar K := PontryaginDual.toUnits η
    have e : (mark (η.comp (classArith K))).toParam = χ.toParam := by
      refine Param.ext (funext fun w => ?_)
      rw [URep.Class.char_toParam, mark_char]
      change conj (η (classArith K w) : ℂ) = (η (classGeom K w) : ℂ)
      rw [classGeom_apply, map_inv, Circle.coe_inv_eq_conj]
    rw [side, e, χ.shifts_toParam]
    rfl
  rw [funext agree]
  apply Symbol.map _ (by fun_prop)
  convert symbolic ch sh using 1
  ext w : 1
  rw [Function.comp_apply, localTime_classArith_arch]

end OAI.NumberTheory.Langlands.LocalChar

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open ArithmeticGeometry.Langlands

open LocalChar

theorem rules [ArchKernel.ShiftLaw] (K : Type) [NontriviallyNormedField K]
    [LocalFld K] [MeasurableSpace K] [BorelSpace K] :
    KernelCalculus K where
  finite := finite_rule
  infinite := arch_rule K

/-- Close the punctured Picard formula. -/
theorem punctured [ArchKernel.ShiftLaw] [HavePicardTrace] [HaveWave] :
    HavePicardWave where
  wave _ := wave_of_symbol (fun _ => kernel_of_local rules) (fun _ => Wave.Laws.basic.sub _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
