module

public import OAI.NumberTheory.Langlands.Rack.Debt
import OAI.NumberTheory.Langlands.Rack.Debt.DebtProof
import OAI.NumberTheory.Langlands.Rack.MarkGeoClosure
import OAI.NumberTheory.Langlands.Rack.TransferClosure
import OAI.NumberTheory.Langlands.Rack.Law
import OAI.NumberTheory.Langlands.TitsOps
import OAI.NumberTheory.Langlands.LMS.Centered
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
Closure of quantitative Rack theorem.
-/

namespace OAI.NumberTheory.Langlands.Rack

open _root_.Filter Topology

lemma limit_pair {X : Type*} [MetricSpace X] [Zero X]
    (ξ : Tits X) (x : X) :
    Tendsto (fun t : ℝ => -pairing x (ξ.ray 0 t) / t) atTop (𝓝 (ξ.busemann 0 x)) := by
  have h := ((ξ.tendsto_Q 0 x).sub (ξ.tendsto_Q 0 0)).sub
    (tendsto_const_nhds.div_atTop tendsto_id (a := dist x 0 ^ 2 / 2))
  rw [Tits.busemann_self, sub_zero, sub_zero] at h
  apply h.congr'
  filter_upwards with t
  simp only [Tits.Q, id_eq, pairing, dist_comm 0 (ξ.ray 0 t)]
  ring

variable {C : Ac} [Tensor C] [Rows C]

lemma geo (S : LMS C) [S.Pure] : Debt.Geo S where
  rank ξ := ⟨rk ξ, fun x => by rw [ξ.rk_ray x zero_le_one, one_mul]⟩
  scale ξ t ht := ⟨dilate t ξ, fun x => by rw [ξ.dilate_ray _ _ ht, mul_one],
    fun x => ξ.dilate_busemann _ x ht⟩
  product ξ η := by
    refine ⟨S.mulEnd ξ η, rk η, rk ξ, fun x y => S.mulEnd_ray .., fun x y => ?_⟩
    apply tendsto_nhds_unique (limit_pair ..)
    apply (((limit_pair ξ x).add (limit_pair η y)).sub_const (rk η * rk x)
      |>.sub_const (rk ξ * rk y)).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [S.mulEnd_ray_zero, S.pairing_mul, S.cross_eq_of_pure, S.cross_eq_of_pure,
      ξ.rk_ray _ ht.le, η.rk_ray _ ht.le]
    simp only [S.rk_zero, zero_add]
    field_simp
    ring

public theorem debtAPI : DebtAPI := by
  let := transferWorks
  let := transferAPI
  let := rayLift
  exact Debt.of_geo (fun S _ => geo S)

end OAI.NumberTheory.Langlands.Rack
