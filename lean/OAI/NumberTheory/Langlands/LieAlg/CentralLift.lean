module

public import OAI.NumberTheory.Langlands.LieCompact
import Mathlib.Topology.Algebra.OpenSubgroup

/-! Central lifts under compact Lie quotients. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

open Set Topology

namespace LieAlg

open MeasureTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsCompactLie G] [IsCompactLie H]

open _root_.MeasureTheory in
/-- Lift a central Lie vector across a compact Lie quotient. -/
lemma exists_fixed_lift (q : G →ₜ* H) (hq : Function.Surjective q)
    (Y : LieAlg H) (hY : ∀ h, Ad h Y = Y) :
    ∃ X, map q X = Y ∧ ∀ g, Ad g X = X := by
  borelize G
  obtain ⟨X,hX⟩ := map_surjective q hq Y
  have hc : Continuous (fun g => Ad g X) :=
    continuous_Ad.comp (continuous_id.prodMk continuous_const)
  have hi : Integrable (fun g => Ad g X) (haarProb G) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨∫ g, Ad g X ∂haarProb G, ?_, fun g => ?_⟩
  · refine ((map q).toLinearMap.toContinuousLinearMap.integral_comp_comm hi).symm.trans ?_
    change ∫ g, map q (Ad g X) ∂haarProb G = Y
    simp [map_Ad, hX, hY]
  · refine ((Ad g).toLieHom.toLinearMap.toContinuousLinearMap.integral_comp_comm hi).symm.trans ?_
    change ∫ k, Ad g (Ad k X) ∂haarProb G = _
    simp_rw [← Ad_mul]
    exact integral_mul_left_eq_self (fun k => Ad k X) g

lemma Ad_trivial_of_abelian (ha : ∀ x y : H, x*y = y*x) (h : H) (Y : LieAlg H) :
    Ad h Y = Y := by
  apply eq_of_exp_smul
  intro t
  rw [← map_smul, exp_Ad, ha h, mul_inv_cancel_right]

lemma exp_mem_center (Y : LieAlg H) (hY : ∀ h, Ad h Y = Y) :
    exp Y ∈ Subgroup.center H :=
  Subgroup.mem_center_iff.mpr fun h => by
    rw [← mul_inv_eq_iff_eq_mul, ← exp_Ad, hY]

/-- A fixed positive power lifts centrally across a compact Lie quotient
with abelian target. -/
lemma exists_pow_center (q : G →ₜ* H) (hq : Function.Surjective q)
    (ha : ∀ x y : H, x*y = y*x) :
    ∃ n : ℕ, 0 < n ∧ ∀ h : H, ∃ g ∈ Subgroup.center G, q g = h ^ n := by
  let S := (Subgroup.center G).map q.toMonoidHom
  have : S.Normal := ⟨fun x hx y => by rw [ha y, mul_inv_cancel_right]; exact hx⟩
  have hs : (S : Set H) ∈ 𝓝 1 := by
    filter_upwards [eventually_exp_log] with h hh
    obtain ⟨X,hX,h⟩ := exists_fixed_lift q hq (log h) (fun _ => Ad_trivial_of_abelian ha _ _)
    exact ⟨exp X, exp_mem_center _ h, by change q _ = _; rw [← exp_map, hX, hh]⟩
  have := S.quotient_finite_of_isOpen (S.isOpen_of_mem_nhds hs)
  exact ⟨S.index, Nat.card_pos, S.pow_index_mem⟩

end LieAlg
end OAI.NumberTheory.Langlands
