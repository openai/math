module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Axis
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.Average

import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Projecting into packets. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

variable {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {n : ℕ}
  {m : Axis G n → ℂ} (hc : Continuous m)
  {R : FRep ℂ (Fin n → G)} (hr : R.IsContinuous)

open Module

/-- Compact left translates of m, curried. -/
def lefts : C(Axis G n, C(Fin n → G, ℂ)) :=
  ContinuousMap.curry ⟨_, hc.comp ((continuous_kIncl.comp continuous_snd).inv.mul
    continuous_fst)⟩

theorem lefts_apply (z k) : lefts hc z k = m ((kIncl k)⁻¹ * z) := by rfl

/-- Compact coordinate coefficient, as the dual vector varies. -/
def coefMap (w : R) : Dual ℂ R →ₗ[ℂ] C(Fin n → G, ℂ) where
  toFun ℓ := ⟨_,hr w ℓ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [IsTopologicalGroup G] in
theorem coefMap_apply (w : R) (ℓ k) : coefMap hr w ℓ k = ℓ (R.ρ k w) := by rfl

variable [CompactSpace G]

/-- Packet of a continuous function: integral against a compact
representation applied to a vector w. -/
def packet (w : R) (t : Times n) : R :=
  (evalEquiv ℂ R).symm
    (avg.toLinearMap ∘ₗ LinearMap.mulLeft ℂ (lefts hc (tIncl t)) ∘ₗ coefMap hr w)

variable (w : R)

theorem packet_eval (ℓ : Dual ℂ R) (t) :
    ℓ (packet hc hr w t) = avg (lefts hc (tIncl t) * coefMap hr w ℓ) :=
  DFunLike.congr_fun ((evalEquiv ℂ R).apply_symm_apply _) ℓ

theorem regular_packet : Regular R (packet hc hr w) := by
  intro ℓ
  simp only [Function.comp_def, packet_eval]
  exact avg.continuous.comp (((lefts hc).continuous.comp continuous_tIncl).mul continuous_const)

theorem packet_act (ℓ : Dual ℂ R) (z t) :
    ℓ (act R z (packet hc hr w) t) =
      avg (lefts hc (tIncl t * z) * coefMap hr w ℓ) := by
  rw [act_apply, ← LinearMap.comp_apply, packet_eval]
  symm
  apply avg_translate _ _ (kPart z)
  intro k
  have e : (kIncl (kPart z * k))⁻¹ * (tIncl t * z) =
      (kIncl k)⁻¹ * tIncl (t * tPart z) :=
    axis_ext (by simp) (by simp)
  simp only [ContinuousMap.mul_apply, lefts_apply, coefMap_apply, e, LinearMap.comp_apply,
    map_mul R.ρ, End.mul_apply]

theorem packet_eq {ι : Type*} [Fintype ι] (z : ι → Axis G n) (c : ℂ)
    (h : ∀ g, ∑ i, m (g * z i) = c * m g) :
    ∑ i, act R (z i) (packet hc hr w) = c • packet hc hr w := by
  funext t
  rw [Finset.sum_apply, Pi.smul_apply]
  apply (evalEquiv ℂ R).injective
  refine LinearMap.ext fun ℓ ↦ ?_
  change ℓ _ = ℓ _
  simp_rw [map_sum, packet_act, map_smul, packet_eval]
  rw [← map_sum, ← map_smul, ← Finset.sum_mul, ← smul_mul_assoc]
  have e : ∑ i, lefts hc (tIncl t * z i) = c • lefts hc (tIncl t) := by
    ext k : 1
    simp [ContinuousMap.sum_apply, lefts_apply, ← mul_assoc, h]
  rw [e]

/-- A uniform bound over compact coordinates at a given time
descends to packet coefficients. -/
theorem packet_le (ℓ : Dual ℂ R) (t : Times n) (r : ℝ)
    (h : ∀ z, tPart z = t → ‖m z‖ ≤ r) :
    ‖ℓ (packet hc hr w t)‖ ≤ r * ‖coefMap hr w ℓ‖ := by
  rw [packet_eval]
  refine (norm_avg _).trans ((norm_mul_le ..).trans
    (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
  have hr : 0 ≤ r := (norm_nonneg _).trans (h (tIncl t) rfl)
  exact ((lefts hc (tIncl t)).norm_le hr).mpr fun k ↦ by rw [lefts_apply]; exact h _ (by simp)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
