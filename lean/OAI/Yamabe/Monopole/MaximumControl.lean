module
public import OAI.Yamabe.Monopole.SpinControl
import Mathlib.Tactic.LinearCombination

namespace OAI

@[expose] public section
noncomputable section
open Yamabe.Manifolds
open Filter
open scoped Yamabe.NormedInstances RealInnerProductSpace Topology
set_option maxSynthPendingDepth 8

namespace Yamabe.Monopole.Equation

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {q q₀ q₁ : Equation X} {x : X} {C D : ℝ}

theorem Coercive.mono (h : q.Coercive C x) (hC : 1 ≤ C) (hCD : C ≤ D) :
    q.Coercive D x := by
  intro v
  have hc : 0 < C := by positivity
  have hd : 0 < D := hc.trans_le hCD
  have hs := sub_nonneg.mpr hCD
  apply (mul_le_mul_iff_right₀ hc).mp
  linear_combination D * h v + ‖v‖^4 * hCD + C*D*hCD

theorem Coercive.mix (h₀ : q₀.Coercive C x) (h₁ : q₁.Coercive C x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ v, q.prescription x v = (1-t) • q₀.prescription x v + t • q₁.prescription x v) :
    q.Coercive C x := by
  intro v
  have := ht.1
  have := sub_nonneg.mpr ht.2
  rw [hr, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  linear_combination (1-t)*h₀ v + t*h₁ v

theorem Growth.mono (h : q.Growth C x) (hCD : C ≤ D) : q.Growth D x :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hCD (by positivity))

theorem Growth.mix (h₀ : q₀.Growth C x) (h₁ : q₁.Growth C x)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1)
    (hr : ∀ v, q.prescription x v = (1-t) • q₀.prescription x v + t • q₁.prescription x v) :
    q.Growth C x := by
  intro v
  have ht0 := ht.1
  have ht' := sub_nonneg.mpr ht.2
  rw [hr]
  apply (norm_add_le ..).trans
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht0, Real.norm_of_nonneg ht']
  linear_combination (1-t)*h₀ v + t*h₁ v

/-- Control constant for ordinary curvature prescription. -/
def momentBound : ℝ := Classical.epsilon fun C =>
  1 ≤ C ∧ ∀ v : Spinor,
  ‖v‖^4 ≤ C * ‖Spinor.moment v‖^2 ∧ ‖Spinor.moment v‖ ≤ C * ‖v‖^2

variable [FiniteDimensional ℝ E]
  {P : Bundle X SO4} {θ : Solder X E4} {α : Connection X SO4}

theorem SpinControl.of_curv
    (hd : ‖spinDifference P θ α x‖ ≤ C) (hc : ‖spinCurvature P θ α x‖ ≤ C) :
    SpinControl P θ α C x :=
  ⟨hd, 0, by simpa using (norm_nonneg _).trans hd, by simpa⟩

theorem SpinControl.lc (hC : 0 ≤ C) (hs : -C ≤ θ.metric.scalar x) :
    SpinControl P θ (θ.leviCivita P) C x :=
  ⟨by simpa [spinDifference], 1, by simpa, by simpa⟩

theorem SpinControl.mono (h : SpinControl P θ α C x) (hCD : C ≤ D) :
    SpinControl P θ α D x := by
  obtain ⟨r, hr, hr'⟩ := h.scalar
  exact ⟨h.diff.trans hCD, r, (neg_le_neg hCD).trans hr, hr'.trans hCD⟩

theorem ControlAt.mono (h : q.ControlAt P C x) (hC : 1 ≤ C) (hCD : C ≤ D) :
    q.ControlAt P D x :=
  ⟨h.spin.mono hCD, h.quartic.mono hC hCD⟩

end Yamabe.Monopole.Equation

end

end

end OAI
