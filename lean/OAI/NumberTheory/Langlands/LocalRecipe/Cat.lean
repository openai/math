module

public import OAI.NumberTheory.Langlands.LocalRecipe.Moderate
public import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.ULPlan.Eventually
public import OAI.NumberTheory.Langlands.ULPlan.Tau

import OAI.NumberTheory.Langlands.Length.Profile
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Local-model ultralimit

Paper 1, calculus:localmodel. Category, length and depth.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalRecipe

open Filter MeasureTheory Depths
open scoped Ac Topology ENNReal

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}}
variable [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)]
variable [∀ i, LocalCore (C i)]
variable [Serre.Available.{max u v}]
variable (R : LocalRecipe U C)

/-- Ultralimit of local models with this recipe. -/
abbrev cat : Ac := R.plan.cat

theorem rep_moderate (X : R.cat) : R.Moderate X.rep :=
  R.plan.ok_rep X

theorem transfers : R.plan.Transfers R.mean (len R.cat) :=
  R.plan.transfers_real _ fun _ => rfl

@[instance_reducible]
def transitions : Tau R.cat where
  tau d := R.plan.step (fun i => R.depth i d)
  tau_nonpos h := R.plan.step_nonpos (fun i => R.depth_nonpos i h)
  tau_add {a b} ha hb X := by
    simp only [depth_add]
    exact R.plan.step_add (fun i => R.depth_nonneg i ha)
      (fun i => R.depth_nonneg i hb) X
  tau_nat d := R.plan.step_nat _

instance : TauDepth R.plan.cat :=
  @Tau.withDepth R.cat _ R.transitions

theorem map_tau (d : ℝ) (X : R.cat) :
    R.plan.map X X (fun i => tau (R.depth i d) (X.rep i)) = tau d X := rfl

theorem killed {d : ℝ} (X : R.cat) (h : ∀ᶠ i in U.f, Killed (R.depth i d) (X.rep i)) :
    Killed d X := by
  rw [killed_iff_tau, ← R.map_tau, ← R.plan.map_zero]
  apply ULPlan.map_congr_ae
  exact h.mono fun _ => killed_iff_tau.mp

theorem exists_killed (X : R.cat) : ∃ d, Killed d X := by
  obtain ⟨d,h⟩ := (R.rep_moderate X).1
  exact ⟨d,R.killed X h⟩

theorem sub_D (d : ℝ) (X : R.cat) :
    R.plan.sub X (fun i => D (R.depth i d) (X.rep i)) = D d X := by
  simp only [← tau_range]
  rw [ULPlan.sub_range, R.map_tau]

theorem sub_K (d : ℝ) (X : R.cat) :
    R.plan.sub X (fun i => K (R.depth i d) (X.rep i)) = K d X := by
  simp only [← tau_ker]
  rw [ULPlan.sub_ker, R.map_tau]

theorem tendsto_h (X : R.cat) (d : ℝ) :
    Tendsto (fun i => (R.mean i).h (X.rep i) (R.depth i d)) U.f (𝓝 ((len R.cat).h X d)) := by
  simp only [← Length.sb_tau_ker]
  rw [← R.map_tau, ← ULPlan.sub_ker]
  exact R.transfers.sb X _

omit [Serre.Available] in
theorem scale_h_le (i : I) (e : Eval (C i)) (X : C i) (t : ℝ)
    {b : ℝ} (h : (evlen e).profile X 0 ≤ b) :
    (R.scale i e).h X t ≤ max (t / R.depth i 1) 0 * b := by
  change (evlen e).h X t / R.depth i 1 ≤ _
  rw [div_le_iff₀ (R.positive i), mul_right_comm, max_mul_of_nonneg _ _ (R.positive i).le,
    div_mul_cancel₀ _ (R.positive i).ne', zero_mul]
  exact ((evlen e).profile_zero_le_iff X b).mp h t

omit [Serre.Available] in
theorem mean_h_le (i : I) (X : C i) (t : ℝ)
    {b : ℝ} (h : ∀ᵐ e ∂R.law i, (evlen e).profile X 0 ≤ b) :
    (R.mean i).h X t ≤ max (t / R.depth i 1) 0 * b :=
  R.mean_le i _ (h.mono fun e => R.scale_h_le i e X t)

instance : (len R.plan.cat).DepthBounded where
  toBalanced := (len R.cat).balanced_of_tau
  bound X := by
    obtain ⟨b,h⟩ := (R.rep_moderate X).2
    refine ⟨b, fun t => le_of_tendsto (R.tendsto_h X t) ?_⟩
    filter_upwards [h] with i hi
    have h' := R.mean_h_le i _ (R.depth i t) hi
    have eq : R.depth i t / R.depth i 1 = t := by
      rw [R.depth_eq i t, mul_div_cancel_left₀ _ (R.positive i).ne']
    rw [eq] at h'
    exact h'

/-- Transitions by an infinitesimal amount become invertible (not necessarily identity). -/
theorem step_isIso {t : I → ℝ} (X : R.cat)
    (ht : Tendsto (fun i => t i / R.depth i 1) U.f (𝓝 0)) :
    (R.plan.step t X).IsIso := by
  obtain ⟨b,h⟩ := (R.rep_moderate X).2
  have hstep : Tendsto (fun i => (R.mean i).h (X.rep i) (t i)) U.f
      (𝓝 ((len R.cat).sb (R.plan.step t X).ker)) := by
    simp only [← Length.sb_tau_ker, ULPlan.step, ← ULPlan.sub_ker]
    exact R.transfers.sb X _
  have hbound : Tendsto (fun i => max (t i / R.depth i 1) 0 * b) U.f (𝓝 0) := by
    simpa only [max_self, zero_mul] using
      (ht.max (tendsto_const_nhds (x := (0 : ℝ)))).mul_const b
  have he := ((len R.cat).sb_nonneg _).antisymm' (le_of_tendsto_of_tendsto hstep hbound
    (h.mono fun i => R.mean_h_le i _ (t i)))
  have hr := (len R.cat).ker_add_rk (R.plan.step t X)
  rw [he, zero_add] at hr
  exact (len_faithful R.cat).isIso_iff.mpr ⟨hr,hr⟩

end OAI.NumberTheory.Langlands.LocalRecipe
