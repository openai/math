module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet.Radii
import OAI.NumberTheory.Langlands.FinPlace.StrongApprox

/-!
# Finite integral approximation and congruence detection
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet

open _root_.NumberField
open scoped Classical

variable (v : FinPlace ℚ) (N : ℕ) [NeZero N]

open IsUltrametricDist

variable {v}

theorem add_bound {x y : v.Comp} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x+y‖ ≤ r := (norm_add_le_max ..).trans (max_le hx hy)

theorem sub_bound {x y : v.Comp} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x-y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact add_bound hx (by rwa [norm_neg])

theorem integral {x : ℚ}
    (hx : ∀ v : FinPlace ℚ, ‖algebraMap ℚ v.Comp x‖ ≤ 1) : ∃ a : ℤ, (a : ℚ) = x := by
  obtain ⟨z,hz⟩ := FinPlace.integral_of_forall x (by
    intro v
    rw [← Place.norm_algebraMap]
    exact hx v)
  exact ⟨_, (Rat.ringOfIntegersEquiv_apply_coe z).trans hz⟩

theorem bad_finite : Set.Finite {v : FinPlace ℚ | v.p.val ∣ N} := by
  have hf : (fun v : FinPlace ℚ => v.p.val) ⁻¹' (N.primeFactors : Set ℕ) |>.Finite :=
    N.primeFactors.finite_toSet.preimage
      (Subtype.val_injective.comp FinPlace.p_injective).injOn
  exact hf.subset fun v hv => Nat.mem_primeFactors.mpr ⟨v.p.prop,hv,NeZero.ne _⟩

theorem approx (x : ∀ v : FinPlace ℚ, v.Comp) (hx : ∀ v, ‖x v‖ ≤ 1) :
    ∃ a : ℤ, ∀ v, ‖(a : v.Comp) - x v‖ ≤ ‖(N : v.Comp)‖ := by
  let B := {v : FinPlace ℚ | v.p.val ∣ N}
  have : Finite B := (bad_finite N).to_subtype
  obtain ⟨y,hi,ho⟩ := FinPlace.exists_strong (Subtype.val : B → _) Subtype.val_injective
    (fun i => Metric.closedBall (x i.val) ‖(N : i.val.Comp)‖)
    (fun i => isOpen_closedBall _ (by simp [NeZero.ne N])) (fun i => ⟨_,Metric.mem_closedBall_self
      (norm_nonneg _)⟩)
  have h (v : FinPlace ℚ) : ‖algebraMap ℚ v.Comp y - x v‖ ≤ ‖(N : v.Comp)‖ := by
    by_cases h : v.p.val ∣ N
    · rw [← dist_eq_norm]
      exact hi ⟨v,h⟩
    rw [norm_one v h]
    refine sub_bound ?_ (hx v)
    rw [Place.norm_algebraMap]
    exact ho v (by rintro ⟨i,rfl⟩; exact h i.prop)
  obtain ⟨a,rfl⟩ := integral (x := y) (by
    intro v
    simpa using add_bound ((h v).trans (norm_natCast_le_one _ _)) (hx v))
  exact ⟨a,fun v => by simpa only [map_intCast] using h v⟩

theorem detect (a : ℤ) :
    (a : ZMod N) = 0 ↔ ∀ v : FinPlace ℚ, ‖(a : v.Comp)‖ ≤ ‖(N : v.Comp)‖ := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨z,rfl⟩ v
    rw [Int.cast_mul, Int.cast_natCast, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_intCast_le_one _ _)
  intro h
  have := NeZero.ne N
  obtain ⟨b,hb⟩ := integral (x := a/N) (by
    intro v
    rw [map_div₀, map_intCast, map_natCast, norm_div, div_le_one
      (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr this))]
    exact h v)
  refine ⟨b,?_⟩
  rw [eq_div_iff (by positivity), mul_comm] at hb
  exact_mod_cast hb.symm

end OAI.NumberTheory.Langlands.HeckeLFunctions.Dirichlet
