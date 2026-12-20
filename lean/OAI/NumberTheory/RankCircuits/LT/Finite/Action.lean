module

public import OAI.NumberTheory.RankCircuits.LT.Finite.Terraces

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT
open XL Auto
open Filter Topology

namespace Spot
open GL2 Amp

variable {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : Spot K (some p))

lemma T_formula (good : Good K p) :
    v.T = v.rootQ⁻¹ •
      (((∑ x ∈ v.reps, point (v.place.postG (upper x) * diagA v.P)) +
        point (diagD v.P)) * v.eK) := by
  have size : v.rootQ + v.rootQ⁻¹ = v.rootQ⁻¹ * ((v.size : ℂ) + 1) := by
    rw [mul_add, mul_one, ← v.rootQ_sq, sq, inv_mul_cancel_left₀ v.rootQ_ne_zero]
  rw [T_gate, size, ← smul_smul]
  refine congrArg _ ?_
  rw [← smul_mul_assoc, ← smul_mul_assoc, v.terrace good,
      add_mul, add_comm (_ * _), add_mul, add_mul]
  congr 1
  · rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [mul_assoc _ v.eI, (v.eI_gate good).eq, ← mul_assoc, mul_assoc _ v.eI, eI_mul_eK,
        map_mul, point_mul, mul_assoc (point (v.place.postG (upper x))),
        weft_gate_global, ← point_mul]
  · rw [(v.eI_gate good).eq, mul_assoc, eI_mul_eK]
    conv_lhs => rw [← v.point_mul_eK v.weft_mem]
    rw [← mul_assoc, ← point_mul, ← map_mul, gate_weft, Place.postG_diagD, P]

lemma T_act (good : Good K p) {f : GL2 (Ade K) → ℂ}
    (hf : Continuous f) (fixed : v.eK.act f = f) (g) :
    v.T.act f g = v.rootQ⁻¹ *
      ((∑ x ∈ v.reps, f (g * v.place.postG (upper x) * diagA v.P)) +
        f (g * diagD v.P)) := by
  have c : Continuous fun y => f (g*y) := by fun_prop
  rw [v.T_formula good, smul_act, mul_act _ _ hf, fixed,
    Pi.smul_apply, smul_eq_mul, act_eq, Amp.add_apply, Amp.sum_apply]
  simp only [point_apply _ c, mul_assoc]

end Spot

end OAI.NumberTheory.RankCircuits.LT
