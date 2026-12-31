module

public import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Normed.Module.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Linear form with prescribed values approximately modulo N

For the deterministic-hash proof of sensors:separation.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample

open _root_.UnitAddTorus MeasureTheory

variable {ι : Type*} [Fintype ι]

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)

private theorem fourier_dense (H : AddSubgroup (UnitAddTorus ι))
    (h : ∀ m : ι → ℤ, m ≠ 0 → ∃ a ∈ H, mFourier m a ≠ 1) :
    Dense (H : Set (UnitAddTorus ι)) := by
  let f : C(UnitAddTorus ι, ℂ) := ⟨fun x => Metric.infDist x H,
    Complex.continuous_ofReal.comp (Metric.continuous_infDist_pt _)⟩
  have hz (m : ι → ℤ) (hm : m ≠ 0) : mFourierCoeff f m = 0 := by
    obtain ⟨a, aH, ha⟩ := h (-m) (neg_ne_zero.mpr hm)
    have hinv (x) : f (a + x) = f x := by
      have hc : (a + ·) '' (H : Set (UnitAddTorus ι)) = H := by
        ext y
        constructor
        · rintro ⟨b, hb, rfl⟩
          exact H.add_mem aH hb
        · intro hy
          exact ⟨-a + y, H.add_mem (H.neg_mem aH) hy, add_neg_cancel_left ..⟩
      have hi := Metric.infDist_image (x := x) (t := H) (isometry_add_left a)
      rw [hc] at hi
      exact congrArg Complex.ofReal hi
    have hadd (x) : mFourier (-m) (a + x) = mFourier (-m) a * mFourier (-m) x := by
      simp [mFourier, fourier_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]
    by_contra hm
    apply ha
    apply mul_right_cancel₀ hm
    rw [one_mul]
    unfold mFourierCoeff
    simpa only [hadd, hinv, smul_eq_mul, mul_assoc, integral_const_mul] using
      integral_add_left_eq_self (μ := volume) (fun x => mFourier (-m) x • f x) a
  have hf (x) : f x = mFourierCoeff f 0 := by
    rw [(hasSum_mFourier_series_apply_of_summable (hasSum_single 0 hz).summable x).unique
      (hasSum_single 0 fun i hi => by rw [hz _ hi, zero_smul]),
      mFourier_zero, ContinuousMap.one_apply, smul_eq_mul, mul_one]
  intro x
  apply (Metric.mem_closure_iff_infDist_zero (ZeroMemClass.coe_nonempty H)).mpr
  rw [Complex.ofReal_injective ((hf x).trans (hf 0).symm)]
  exact Metric.infDist_zero_of_mem H.zero_mem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For integer-linearly independent vectors, prescribe values modulo N. -/
public theorem prescribe_form (v : ι → E) (hv : ∀ m : ι → ℤ, (∑ i, m i • v i) = 0 → m = 0)
    (a : ι → ℝ) {N ε : ℝ} (hN : 0 < N) (hε : 0 < ε) :
    ∃ l : E →L[ℝ] ℝ, ∀ i, ∃ k : ℤ, |l (v i) - (a i + k * N)| < ε := by
  let F : (E →L[ℝ] ℝ) →+ UnitAddTorus ι :=
    { toFun := fun l i => (l (v i) : UnitAddCircle)
      map_zero' := by ext; simp
      map_add' := by intros; ext; simp }
  have hd : DenseRange F := by
    apply fourier_dense F.range
    intro m hm
    let x := ∑ i, m i • v i
    have hx : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr (mt (hv m) hm)
    obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ x hx
    let g : E →L[ℝ] ℝ := ((1 / 2) / ‖x‖) • l
    refine ⟨F g, ⟨g, rfl⟩, ?_⟩
    have hg : g x = 1 / 2 := by simp [g, hl, hx]
    have hh := congrArg Complex.ofReal hg
    simp only [x, map_sum, map_zsmul, zsmul_eq_mul] at hh
    push_cast at hh
    change (∏ i, fourier (m i) (g (v i) : UnitAddCircle)) ≠ _
    simp_rw [fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum]
    simp_rw [mul_assoc]
    simp_rw [← Finset.mul_sum]
    rw [hh, show (2 : ℂ) * _ = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num
  obtain ⟨g, hg⟩ := hd.exists_dist_lt (fun i => ((a i / N : ℝ) : UnitAddCircle)) (div_pos hε hN)
  refine ⟨N • g, fun i => ?_⟩
  rw [dist_comm] at hg
  have hi := (dist_le_pi_dist _ _ i).trans_lt hg
  change dist (g (v i) : UnitAddCircle) _ < _ at hi
  rw [dist_eq_norm, ← AddCircle.coe_sub, AddCircle.norm_eq, inv_one,
    one_mul, mul_one, lt_div_iff₀ hN] at hi
  let k := round (g (v i) - a i / N)
  refine ⟨k, ?_⟩
  rw [smul_apply, smul_eq_mul,
    show N * _ - _ = (g (v i) - a i / N - k) * N by field_simp; ring, abs_mul, abs_of_pos hN]
  exact hi

end OAI.NumberTheory.Langlands.ArithmeticIntersections.SensorSample
