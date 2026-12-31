module

public import OAI.NumberTheory.Langlands.HilbRepDefs
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Analysis.Normed.Operator.Extend

/-!
# Completing a representation

Given a group action on a space with semi-definite inner product
and suitable continuity and boundedness, extend to a Hilbert representation.
-/

open Filter Topology
open scoped InnerProductSpace

public section

namespace OAI.NumberTheory.Langlands.HilbRep

variable {G : Type*} [Group G] [TopologicalSpace G]
  {V : Type} [AddCommGroup V] [Module ℂ V]
  (ρ : G →* Module.End ℂ V)

/-- Extend a locally uniformly bounded action to the completion. -/
theorem extend_action {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (j : V →ₗ[ℂ] E) (hd : DenseRange j)
    (hc : ∀ x : V, Continuous fun g ↦ j (ρ g x))
    (hb : ∀ g : G, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝 g, ∀ x, ‖j (ρ h x)‖ ≤ C * ‖j x‖) :
    ∃ σ : G →* E →L[ℂ] E, (∀ y, Continuous fun g ↦ σ g y) ∧
      ∀ g x, σ g (j x) = j (ρ g x) := by
  let σ (g : G) := (j.comp (ρ g)).extendOfNorm j
  have e (g x) : σ g (j x) = j (ρ g x) := by
    obtain ⟨C, -, h⟩ := hb g
    exact LinearMap.extendOfNorm_eq hd ⟨C, h.self_of_nhds⟩ x
  refine ⟨⟨⟨σ, ?_⟩, fun g h => ?_⟩, ?_, e⟩
  · ext y
    refine hd.induction_on y (isClosed_eq (σ 1).continuous continuous_id) ?_
    intro x
    change σ 1 (j x) = j x
    rw [e, map_one]
    rfl
  · ext y
    change σ (g * h) y = σ g (σ h y)
    refine hd.induction_on y (isClosed_eq (σ _).continuous
      ((σ _).continuous.comp (σ _).continuous)) ?_
    intro x
    rw [e, map_mul, e, e]
    rfl
  · intro y
    change Continuous fun g => σ g y
    refine continuous_iff_continuousAt.mpr fun g => Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨C, hC, h⟩ := hb g
    obtain ⟨x, hx⟩ := hd.exists_dist_lt y (show 0 < ε / 3 / C by positivity)
    have H : ∀ᶠ h in 𝓝 g, dist (σ h y) (σ h (j x)) < ε / 3 := by
      filter_upwards [h] with h hh
      rw [dist_eq_norm_sub, ← map_sub]
      refine (LinearMap.norm_extendOfNorm_apply_le hd C hh _).trans_lt ?_
      rw [← dist_eq_norm_sub]
      exact (lt_div_iff₀' hC).mp hx
    have c : Continuous (fun h => σ h (j x)) := by simp_rw [e]; exact hc x
    filter_upwards [H, Metric.tendsto_nhds.mp c.continuousAt (ε / 3) (by positivity)]
      with h h₁ h₂
    refine (dist_triangle4 _ (σ h (j x)) (σ g (j x)) _).trans_lt ?_
    rw [dist_comm (σ g (j x))]
    exact (add_lt_add (add_lt_add h₁ h₂) H.self_of_nhds).trans_le (by linarith)

open UniformSpace in
/-- Complete a representation from a semi-definite inner product. -/
theorem exists_completion (p : PreInnerProductSpace.Core ℂ V)
    (hc : ∀ x y : V, Continuous fun g => (p.inner (ρ g x - y) (ρ g x - y)).re)
    (hb : ∀ g : G, ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝 g, ∀ x,
      (p.inner (ρ h x) (ρ h x)).re ≤ C * (p.inner x x).re) :
    ∃ (π : HilbRep G) (j : V →ₗ[ℂ] π), DenseRange j ∧
      (∀ g x, π.ρ g (j x) = j (ρ g x)) ∧
      ∀ x y, ⟪j x, j y⟫_ℂ = p.inner x y := by
  let : SeminormedAddCommGroup V :=
    @InnerProductSpace.Core.toSeminormedAddCommGroup _ _ _ _ _ p
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore p
  let j : V →ₗ[ℂ] Completion V := Completion.toComplL.toLinearMap
  have hj : DenseRange j := Completion.denseRange_coe
  have i (x y : V) : ⟪j x, j y⟫_ℂ = p.inner x y := Completion.inner_coe _ _
  have n (x : V) : ‖j x‖ = √(p.inner x x).re := by
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), i]
    rfl
  obtain ⟨σ, c, e⟩ := extend_action ρ j hj (by
    intro x
    refine continuous_iff_continuousAt.mpr fun g => tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have cg : Continuous (fun h => ‖j (ρ h x) - j (ρ g x)‖) := by
      simp_rw [← map_sub, n]
      exact (hc _ _).sqrt
    simpa only [sub_self, norm_zero] using cg.tendsto g) (by
    intro g
    obtain ⟨C, hC, h⟩ := hb g
    refine ⟨√C, by positivity, ?_⟩
    filter_upwards [h] with h hh x
    rw [n, n, ← Real.sqrt_mul hC.le]
    exact Real.sqrt_le_sqrt (hh x))
  exact ⟨{ V := Completion V, ρ := σ, continuous_ρ := c }, j, hj, e, i⟩

end OAI.NumberTheory.Langlands.HilbRep
