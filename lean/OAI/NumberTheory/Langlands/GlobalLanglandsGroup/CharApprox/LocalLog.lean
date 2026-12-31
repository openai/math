module

public import OAI.NumberTheory.Langlands.LocalChar.Exponent
public import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# Properness of the local modulus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox

open Set

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

lemma proper_real_modulus : IsProperMap (fun x : K ↦ (modulus K x : ℝ)) := by
  have hc : Continuous (fun x : K ↦ (modulus K x : ℝ)) :=
    NNReal.continuous_coe.comp (continuous_modulus K)
  refine isProperMap_iff_isCompact_preimage.mpr ⟨hc, fun S hS ↦ ?_⟩
  obtain ⟨r, hr⟩ := hS.bddAbove
  refine (isCompact_closedBall (0 : K) (max 1 r)).of_isClosed_subset
    (hS.isClosed.preimage hc) ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  rcases le_total ‖x‖ 1 with h|h
  · exact le_max_of_le_left h
  · have h' : (modulus K x : ℝ) ≤ r := hr hx
    rw [coe_modulus] at h'
    exact le_max_of_le_right ((le_self_pow₀ h (absDegree_pos K).ne').trans h')

/-- The log modulus homomorphism. -/
def localLog : Kˣ →ₜ* Multiplicative ℝ where
  toFun x := .ofAdd (Real.log (modulus K x))
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, map_mul, NNReal.coe_mul, Real.log_mul
      (LocalChar.modulus_pos K x).ne' (LocalChar.modulus_pos K y).ne', ofAdd_add]
  continuous_toFun := ((proper_real_modulus K).continuous.comp Units.continuous_val).log
    (fun x ↦ (LocalChar.modulus_pos K x).ne')

lemma proper_localLog : IsProperMap (localLog K) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨(localLog K).continuous, fun S hS ↦ ?_⟩
  have eqn : Units.val '' ((localLog K) ⁻¹' S) =
      (fun x : K ↦ (modulus K x : ℝ)) ⁻¹' ((fun t : Multiplicative ℝ ↦ Real.exp t.toAdd) '' S) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨_, hy, Real.exp_log (LocalChar.modulus_pos K y)⟩
    · rintro ⟨t, ht, (h : Real.exp t.toAdd = (modulus K x : ℝ))⟩
      have hx : x ≠ 0 := by
        rintro rfl
        rw [map_zero, NNReal.coe_zero] at h
        exact Real.exp_ne_zero _ h
      refine ⟨Units.mk0 x hx, ?_, rfl⟩
      change Multiplicative.ofAdd (Real.log (modulus K x)) ∈ S
      rw [← h, Real.log_exp]
      exact ht
  rw [Units.isEmbedding_val₀.isCompact_iff, eqn]
  exact (proper_real_modulus K).isCompact_preimage (hS.image Real.continuous_exp)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.CharApprox
