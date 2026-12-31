module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.LevelTower
public import OAI.NumberTheory.Langlands.Profile.Basic

/-!
# Measurable return sample with cofinite straight projections
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ArithmeticIntersections Arith _root_.MeasureTheory Filter TimeGroup
open scoped Ac

open scoped Topology

variable {B : Base}

structure Beacon (T : Tower B) where
  motion : PrimeMotion B.P T.K
  retained : motion.retained = Set.univ
  measurable (p) : Measurable (motion.h p)
  horizon : motion.Horizon
  agrees (q : LieQuotient T.K) :
    ∀ᶠ p in cofinite, ∀ e, q.proj (motion.h p e) = (T.motion q).h p e

namespace Beacon

variable {T : Tower B} (b : T.Beacon)

/-- Sampling address e ↦ (x,1) / α(p,e). -/
def address (x : ℝ) (p) (e : B.P.Eval p) : T.Z :=
  (Multiplicative.ofAdd (logPrime p - x), b.motion.h p e)⁻¹

theorem measurable_address (x p) : Measurable (b.address x p) :=
  (measurable_const.prodMk (b.measurable p)).inv

theorem mean {I : Type} {l : Filter I} (r : Reel l) {f : Profile T.K}
    (hf : Continuous f) :
    Tendsto (fun i => ∑ p ∈ r.window i, deltaPrime p *
      ∫ e, f (b.address (r.center i) p e) ∂B.P.law p) l (𝓝 f.mass) := by
  have hc : Continuous f.check := hf.comp continuous_inv
  have he : ∫ x, f.check x ∂kappa T.K = f.mass := integral_inv_eq_self _ _
  rw [← he]
  refine ((b.horizon _ hc f.check.hasCompactSupport).comp r.high).congr' ?_
  obtain ⟨C,hC⟩ := exists_time_bound f.check.hasCompactSupport

  filter_upwards [r.surrounds C] with i hi
  dsimp only [Function.comp_apply]
  rw [horizonSum_eq_sum hC, Finset.sum_subset hi
    (fun p _ => horizonTerm_zero_of_notMem hC p)]
  refine Finset.sum_congr rfl fun p _ => ?_
  unfold horizonTerm
  rw [b.motion.measure_of_mem (by simp [b.retained]), b.motion.law_eq_map p (b.measurable p).aemeasurable,
    integral_map (b.measurable p).aemeasurable]
  · rfl
  · exact (hc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable

end Beacon
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
