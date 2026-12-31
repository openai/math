module

public import OAI.NumberTheory.Langlands.Tits.TitsDefs
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Response

import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Tactic.FieldSimp
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Durations

/-!
# Response at infinity

For a pricing probe against an exact direction the target is simply
minus the Busemann cocycle. We always use the speed in price-time; the
tilting parameter in this calibration will be 1.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Langlands

open _root_.Filter Topology

variable {X : Type*} [MetricSpace X]

def beta (ξ : Tits X) (o b : X) : ℝ := -ξ.busemann o b

/-- The directional derivative of beta when moving towards b. -/
def Bias (ξ : Tits X) (o b : X) (a : ℝ) : Prop :=
  Tendsto (fun t ↦ beta ξ o (interp o b t) / t) (𝓝[>] 0) (𝓝 a)


@[simp] theorem beta_self (ξ : Tits X) (o : X) : beta ξ o o = 0 := by
  simp [beta]

variable [CAT0 X]

theorem beta_add (ξ : Tits X) (o a b : X) :
    beta ξ o a + beta ξ a b = beta ξ o b := by
  rw [beta, beta, beta, ← neg_add, ξ.busemann_add]

theorem beta_comm (ξ : Tits X) (o b : X) :
    beta ξ o b = -beta ξ b o :=
  eq_neg_of_add_eq_zero_left (by rw [beta_add, beta_self])

theorem continuous_beta (ξ : Tits X) (o : X) : Continuous (beta ξ o) :=
  continuous_iff_continuousAt.mpr fun _ ↦ (tendsto_const_nhds.busemann
    tendsto_const_nhds tendsto_id).neg

variable {t D : ℝ}

omit [CAT0 X] in
private theorem response_Q (ξ : Tits X) (o b : X) (hD : 0 ≤ D) :
    response (ξ.ray o D) D o b = -ξ.Q o b D := by
  have e := ξ.dist_ray o hD le_rfl
  rw [Tits.ray_zero, sub_zero, abs_of_nonneg hD] at e
  rw [response, Tits.Q, dist_comm o, e, mul_pow]
  ring

theorem beta_near_response (ξ : Tits X) (o b y : X) (hD : 0 < D) :
    |beta ξ o b - response y D o b| ≤
      dist o b * dist (ξ.ray o D) y / D + dist o b ^ 2 / (2*D) := by
  rw [add_comm]
  refine (abs_sub_le _ (response (ξ.ray o D) D o b) _).trans (add_le_add ?_
    (abs_response_sub_le _ _ _ _ hD))
  rw [response_Q _ _ _ hD.le, beta, abs_of_nonneg (sub_nonneg.mpr
    (neg_le_neg (ξ.busemann_le_Q o b hD)))]
  linarith [ξ.Q_le o b hD]

omit [CAT0 X] in
theorem response_le_beta (ξ : Tits X) (o b : X) (hD : 0 < D) :
    response (ξ.ray o D) D o b ≤ beta ξ o b := by
  rw [response_Q _ _ _ hD.le]
  exact neg_le_neg (ξ.busemann_le_Q o b hD)

omit [CAT0 X] in
theorem le_beta_reserving (ξ : Tits X) (o b : X) (hD : 0 < D) (ht : t < 1) :
    (1+t) * (D*dist ξ 0)^2 - dist b (ξ.ray o D)^2 / (1-t) ≤
      2*D * beta ξ o b := by
  rw [beta, sub_le_iff_le_add', ← sub_le_iff_le_add, le_div_iff₀ (sub_pos.mpr ht)]
  have : 0 < 1 - t := sub_pos.mpr ht
  linear_combination
    2*D*(1-t) * ξ.busemann_le_dist_sub o b hD.le +
      sq_nonneg (dist b (ξ.ray o D) - (1-t)*D*dist ξ 0)

theorem le_beta_short (ξ : Tits X) (o y : X) (hD : 0 < D)
    (ht : 0 ≤ t) (ht' : t < 1) :
    t * ((D * dist ξ 0)^2 + dist o y^2 - dist y (ξ.ray o D)^2 / (1-t)) ≤
      2*D * beta ξ o (interp o y t) := by
  apply le_trans _ (le_beta_reserving _ _ _ hD ht')
  have h := dist_interp_sq_le o y (ξ.ray o D) ht ht'.le
  have e := ξ.dist_ray o hD.le le_rfl
  rw [Tits.ray_zero, sub_zero, abs_of_pos hD, dist_comm] at e
  rw [e] at h
  have : 0 < 1-t := sub_pos.mpr ht'
  linear_combination (norm := (field_simp; ring_nf; exact le_rfl)) h/(1-t)

variable {ξ : Tits X} {o b : X} {a : ℝ}

omit [CAT0 X] in
theorem Bias.uniq {a' : ℝ} (h : Bias ξ o b a) (h' : Bias ξ o b a') : a = a' :=
  tendsto_nhds_unique h h'

theorem Bias.le (h : Bias ξ o b a) : beta ξ o b ≤ a := by
  apply ge_of_tendsto h
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [le_div_iff₀ hs.1, beta, beta]
  have q := ξ.busemann_interp_le o o b hs.1.le hs.2
  rw [ξ.busemann_self] at q
  linarith

theorem Bias.interp (h : Bias ξ o b a) (ht : 0 < t) (ht' : t ≤ 1) :
    Bias ξ o (interp o b t) (a*t) := by
  have f : Tendsto (fun s ↦ s*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (show Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) from
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).mul_const t
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
      exact mul_pos hs.1 ht
  apply (((Tendsto.comp h f).mul_const t)).congr'
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
  rw [Function.comp_apply, interp_interp_left _ _ ht.le ht' hs.1.le hs.2]
  field_simp

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
