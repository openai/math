module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Tape
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Forecasts on a deterministic price box
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open Set

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {E : Experiments D} {B : Book D}

namespace Tape
open MeasureTheory
variable (T : Tape E B)

include T in
theorem positive (z) (hz : z ∈ B.zone) (i) : 0 < z i :=
  (T.rep.positive i).trans_le (hz.1 i)

include T in
private theorem order (k : B.K) (x : D) (hx : x ∈ tsupport (B.f k))
    {y z} (hy : y ∈ B.zone) (hz : z ∈ B.zone)
    (h : y (B.src k) ≤ scale x * y (B.dst k)) :
    z (B.src k) ≤ scale x * z (B.dst k) := by
  by_cases e : B.src k = B.dst k
  · rw [e] at h ⊢
    have a : 1 ≤ scale x := (mul_le_mul_iff_left₀ (T.positive _ hy _)).mp
      ((one_mul _).le.trans h)
    exact le_mul_of_one_le_left (T.positive _ hz _).le a
  by_contra! w
  have conn : IsPreconnected B.zone := (convex_Icc ..).isPreconnected
  obtain ⟨p,hp,eq⟩ := conn.intermediate_value₂ hy hz (continuous_apply _).continuousOn
    ((continuous_apply _).const_mul (scale x)).continuousOn h w.le
  exact T.rep.avoids k e p hp x hx eq

include T in
theorem forecast (k : B.K) :
    ∃ a b : ℝ, ∀ z ∈ B.zone, avgTest (z (B.src k)) (z (B.dst k)) (B.f k) =
      a*z (B.src k) + b*z (B.dst k) := by
  let S := {x : D | B.lo (B.src k) ≤ scale x * B.lo (B.dst k)}
  have ms : MeasurableSet S :=
    (isClosed_le continuous_const (continuous_scale.mul continuous_const)).measurableSet
  let f := S.indicator (B.f k)
  let g := Sᶜ.indicator (scale * B.f k)

  have t := T.rep.test k _ T.lo
  have hf : Integrable f vol :=
    (t.continuous.integrable_of_hasCompactSupport t.hasCompactSupport).indicator ms
  have hg : Integrable g vol :=
    ((continuous_scale.mul t.continuous).integrable_of_hasCompactSupport
      t.hasCompactSupport.mul_left).indicator ms.compl
  refine ⟨∫ x, f x ∂vol, ∫ x, g x ∂vol, ?_⟩
  intro z hz
  rw [avgTest,← integral_mul_const,← integral_mul_const,
    ← integral_add (hf.mul_const _) (hg.mul_const _)]
  refine integral_congr_ae (.of_forall ?_)
  intro x; dsimp [f,g]
  by_cases h : x ∈ S
  · rw [indicator_of_mem h,indicator_of_notMem (not_not.mpr h),zero_mul,add_zero]
    by_cases hx : x ∈ tsupport (B.f k)
    · rw [min_eq_left (T.order k x hx T.lo hz h),mul_comm]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  rw [indicator_of_notMem h,indicator_of_mem h,zero_mul,zero_add,Pi.mul_apply]
  by_cases hx : x ∈ tsupport (B.f k)
  · have l := le_of_not_ge (fun a => h (T.order k x hx hz T.lo a))
    rw [min_eq_right l]; ring
  simp [image_eq_zero_of_notMem_tsupport hx]

end Tape
end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
