module

public import OAI.NumberTheory.Langlands.LocalFieldBasic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Local idelic time
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Set

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

theorem modulus_coe_pos (x : Kˣ) : 0 < (modulus K x : ℝ) := by
  rw [coe_modulus]
  exact pow_pos (norm_pos_iff.mpr x.ne_zero) _

/-- Local component of the idelic time, the **negative** logarithm of modulus. -/
def localTime : Kˣ →ₜ* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (-Real.log (modulus K x))
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, NNReal.coe_mul,
      Real.log_mul (modulus_coe_pos K x).ne' (modulus_coe_pos K y).ne', neg_add]
    rfl
  continuous_toFun := continuous_ofAdd.comp ((NNReal.continuous_coe.comp
    ((continuous_modulus K).comp Units.continuous_val)).log
      (fun x => (modulus_coe_pos K x).ne')).neg

theorem localTime_apply (x : Kˣ) :
    (localTime K x).toAdd = -Real.log (modulus K x) := rfl

theorem exp_neg_localTime (x : Kˣ) :
    Real.exp (-(localTime K x).toAdd) = modulus K x := by
  rw [localTime_apply, neg_neg, Real.exp_log (modulus_coe_pos K x)]

theorem localTime_norm (x : Kˣ) :
    (localTime K x).toAdd = -(absDegree K * Real.log ‖(x : K)‖) := by
  rw [localTime_apply, coe_modulus, Real.log_pow]

theorem norm_of_localTime (x : Kˣ) :
    ‖(x : K)‖ = Real.exp (-(localTime K x).toAdd / absDegree K) := by
  have hd : (absDegree K : ℝ) ≠ 0 := by exact_mod_cast (absDegree_pos K).ne'
  rw [localTime_norm, neg_neg, mul_div_cancel_left₀ _ hd,
    Real.exp_log (norm_pos_iff.mpr x.ne_zero)]

theorem isProperMap_localTime : IsProperMap (localTime K) := by
  change IsProperMap (fun x => (localTime K x).toAdd)
  have hc : Continuous (fun x => (localTime K x).toAdd) := (localTime K).continuous
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun C hC => ?_⟩
  let R := (fun t : ℝ => Real.exp (-t / absDegree K)) '' C
  have hR : IsCompact R := hC.image (by fun_prop)
  have : IsCompact {x : Kˣ | ‖(x : K)‖ ∈ R} := by
    rw [Units.isEmbedding_val₀.isCompact_iff,
      show Units.val '' {x : Kˣ | ‖(x : K)‖ ∈ R} = (‖·‖) ⁻¹' R from ?_]
    · obtain ⟨a, ha⟩ := hR.bddAbove
      refine (isCompact_closedBall (0 : K) a).of_isClosed_subset
        (hR.isClosed.preimage continuous_norm) ?_
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      exact ha hx
    · refine Subset.antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hx) ?_
      intro x hx
      have hx' : 0 < ‖x‖ := by
        obtain ⟨t, _, ht⟩ := hx
        exact (Real.exp_pos _).trans_eq ht
      exact ⟨Units.mk0 x (norm_pos_iff.mp hx'), hx, rfl⟩
  exact this.of_isClosed_subset (hC.isClosed.preimage hc)
    fun x hx => ⟨_, hx, (norm_of_localTime K x).symm⟩

end OAI.NumberTheory.Langlands
