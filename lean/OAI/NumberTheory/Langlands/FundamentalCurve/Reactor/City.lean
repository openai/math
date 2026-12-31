module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Market
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reactor.Tips

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Reactor

open Entangle MeasureTheory Filter Set Topology
open scoped ENNReal Matrix.Norms.Elementwise


namespace City

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {h : Ω → Pay} (hi : ∀ U, Integrable (fun ω => h ω U) μ)
include hi

lemma down (U) : (incomeBook μ h).down U = tips μ (-(fun ω => h ω U)) := by
  funext t
  unfold Book.down Book.put incomeBook tips
  simp only [Pi.neg_apply]
  rw [mul_comm,← smul_eq_mul, ← integral_const,
    ← integral_sub (hi U) (integrable_const _),
    ← integral_sub (Tips.integ (hi U) _) (show Integrable (fun ω => h ω U - -t) μ
      from (hi U).sub (integrable_const _))]
  exact integral_congr_ae (.of_forall fun ω => by
    change max (h ω U - -t) 0 - (h ω U - -t) = max (-(h ω) U - t) 0
    cases max_cases (h ω U - -t) 0 <;>
      cases max_cases (-h ω U - t) 0 <;> linarith)

lemma bill (U t) : (incomeBook μ h).bill U t =
    tips μ (fun ω => h ω U) t + tips μ (-(fun ω => h ω U)) t := by
  rw [← down hi]
  rfl

lemma market {σ} (pos : MemLp (fun ω => max (h ω (A σ)) 0) 2 μ)
    (neg : MemLp (fun ω => max (-h ω (B σ)) 0) 2 μ) :
    Market σ (incomeBook μ h) where
  valid U := ⟨Tips.flow (hi U), by rw [down hi]; exact Tips.flow (hi U).neg⟩
  mean := by
    refine ⟨⟨⟨(incomeBook μ h).mean,?_⟩,?_⟩,rfl⟩
    · intro U V
      simpa [incomeBook] using integral_add (hi U) (hi V)
    · intro c U
      simp [incomeBook,integral_const_mul]
  vanishes U := by
    rw [funext (bill hi U)]
    simpa using (Tips.vanishes (hi U)).add (Tips.vanishes (hi U).neg)
  pos := Tips.finite (hi _) pos
  neg := by rw [down hi]; exact Tips.finite (hi _).neg neg

lemma L2 (U) (b : liquid ((incomeBook μ h).bill U) ≠ ∞) :
    MemLp (fun ω => h ω U) 2 μ := by
  rw [funext (bill hi U),Tips.double (hi U)] at b
  rw [memLp_two_iff_integrable_sq (hi U).1]
  refine ⟨?_,(hasFiniteIntegral_iff_ofReal (.of_forall fun _ => sq_nonneg _)).mpr
    (lt_top_iff_ne_top.mpr b)⟩
  exact (hi U).1.aemeasurable.pow_const _ |>.aestronglyMeasurable

lemma value (U) (b : MemLp (fun ω => h ω U) 2 μ) :
    (liquid ((incomeBook μ h).bill U)).toReal = ∫ ω, (h ω U)^2 ∂μ := by
  rw [funext (bill hi U),Tips.double (hi U),
    ← ofReal_integral_eq_lintegral_ofReal b.integrable_sq (.of_forall fun _ => sq_nonneg _),
    ENNReal.toReal_ofReal (integral_nonneg fun _ => sq_nonneg _)]

end City
end OAI.NumberTheory.Langlands.FundamentalCurve.Reactor
