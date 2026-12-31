module

public import OAI.NumberTheory.Langlands.TangentAPI

import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.GaussianPair.Chernoff

/-!
# Opposite residue flags on one segment
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.Resid.Good

open Geometry.Langlands
open _root_.Filter Topology Real

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [MetricSpace X] [CAT0 X]
  {x y z : X} {R : Type*} [CompleteLattice R] [Ranked R]
  {D : Resid z R} (h : D.Good)

include h

theorem cross {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hz : z = interp x y t) :
    (D.log x).pair (D.log y) = -t*(1-t)*dist x y ^2 := by
  have lim : Tendsto (fun s : ℝ => t*(2*(1-t)+t*s)*dist x y ^2) (𝓝[>] 0)
      (𝓝 (t*(2*(1-t)+t*0)*dist x y ^2)) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    apply Continuous.tendsto
    fun_prop
  have p : -2 * (D.log x).pair (D.log y) = t*(2*(1-t)+t*0)*dist x y ^2 := by
    refine tendsto_nhds_unique ?_ lim
    refine (h.first_variation x y).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with s hs
    have a := interp_interp x y ht ht' (show 0 ≤ (0:ℝ) by exact le_rfl) zero_le_one
      hs.1.le hs.2
    rw [interp_zero, mul_zero, add_zero] at a
    have nn := sub_nonneg.mpr hs.2
    rw [hz,a, dist_interp_right x y (mul_nonneg nn ht)
      ((mul_le_of_le_one_right nn ht').trans (sub_le_self _ hs.1.le)),
      dist_interp_right x y ht ht', div_eq_iff hs.1.ne']
    ring
  linarith

theorem opposite [CutOK R] {S : Set X} (hs : GaussianStates S)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) (hi : z = interp x y t)
    {u v : ℝ} (hu : 0 < (1-t)*u + t*v) :
    Disjoint ((D.log x).ge u) ((D.log y).ge v) := by
  rw [disjoint_iff, eq_comm]
  apply eq_of_le_of_rk_ge bot_le
  rw [rk_bot]
  have hp := h.gaussianPair hs hz hx hy
  have l : dist z x = t * dist x y := hi ▸ dist_interp_left _ _ ht ht'
  have r : dist z y = (1-t) * dist x y := hi ▸ dist_interp_right _ _ ht ht'
  rw [l, r, cross h ht ht' hi] at hp
  refine ge_of_tendsto (Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.atTop_mul_const hu)) ?_
  filter_upwards [eventually_ge_atTop 0] with n hn
  refine (hp.chernoff_inf u v (mul_nonneg hn (sub_nonneg.mpr ht'))
    (mul_nonneg hn ht)).trans_eq ?_
  simp only [Function.comp_apply, id_eq]
  congr 1
  ring

end OAI.NumberTheory.Langlands.Resid.Good
