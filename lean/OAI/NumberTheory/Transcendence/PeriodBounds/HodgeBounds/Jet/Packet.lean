module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet.Step
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Stage
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StepRoutes
public import OAI.Analysis.PermutationMatrix

/-!
# Packet short runs

*Arithmetic estimates* H.6(b), K.3.1. Quantitative short estimate at any packet embedding
on a good stage. In particular these are the small strides used in
assembling gate paths. Also applicable to other paths (radius
`4 * dist` with some room; compact-family estimate).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet

open Filter Metric
open scoped Matrix.Norms.L2Operator

section

variable {T : Type} [TopologicalSpace T]
variable (P : MarkedLines T)

/-- Geometry for a short estimate in a fiber at `t`.
Use coordinate disk of radius `a`, with room `M⁻¹`. -/
structure Dash (M a : ℝ) (t : T) (x y : P.Y) : Prop where
  dist_le : 4 * dist (P.z x) (P.z y) ≤ a
  norm_le : ‖P.z y‖ ≤ M
  bound : a ≤ M
  paths :
    let D := ball (P.z y) (a + M⁻¹)
    ∃ f : ℂ → P.Y, ContinuousOn f D ∧
      (∀ w ∈ D, P.co (f w) = (t, w)) ∧
      f (P.z x) = x ∧ f (P.z y) = y

end

section

variable [Digit] {V : Chapel} {I : Type}

/-- The step in MarkedLines markings at one embedding. -/
def run (a : Hour V I) {i : I} (p : a.Choice i) (j : V.J) (N : ℕ)
    (fr : Kit (V.f j).C ((V.f j).levels N))
    {X : Type} [Fintype X] [DecidableEq X] (ρ : (V.f j).group N →* Equiv.Perm X)
    (x y : (V.f j).P.Y) (normalize : Bool) (d m : ℕ) :
    Matrix (X × Fin d) (X × Fin d) ℂ :=
  step _ _ fr p.σ ρ ((a.stop p).fr j N x) ((a.stop p).fr j N y) normalize d m

end

/-- Packet estimate. Uniform for fixed level and frame data per slot, on
a closed subdisk of the s-disk (for a fiber-only frame use just s = 0).
The cutoff for c₁ depends only on L (a radius range used for NON-normalized
steps). Then M is an additional bound for patch compactness, used only in
the prefactor.

See `dash_smallStep` for application in either direction along small strides.
-/
def PacketShort : Prop :=
  ∀ (L : ℝ), 0 < L → ∀ᶠ c₁ : ℕ in atTop,
  ∀ [Digit] {V : Chapel} {I : Type} [Finite I]
    {a : Hour V I} {m : Stage V}, a.AdmissibleStage m →
  ∀ {R : ℝ}, R < m.size →
  ∀ {M : ℝ}, 0 < M →
  ∀ (j : V.J) (N : ℕ) (fr : Kit (V.f j).C ((V.f j).levels N))
    {vary : Bool}, Ready _ _ fr a.b vary →
  ∃ C : ℝ, 0 < C ∧
    ∀ {i : I} (p : a.Choice i) {s : ℂ}, ‖s‖ ≤ R → (vary = false → s = 0) →
    ∀ {x y : (V.f j).P.Y} {r : ℝ}, Dash (V.f j).P M r (a.place p s) x y →
    ∀ (normalize : Bool), (normalize = false → L⁻¹ ≤ r ∧ r ≤ L) →
    ∀ {X : Type} [Fintype X] [DecidableEq X] (ρ : (V.f j).group N →* Equiv.Perm X)
      (d : ℕ),
      ‖run a p j N fr ρ x y normalize d (c₁ * d) - 1‖ ≤ C * Real.exp (-(d : ℝ))

lemma dash_smallStep {T : Type} [TopologicalSpace T]
    {P : MarkedLines T} {L : ℝ} {t : T} {x y : P.Y}
    (h : SmallStep P.co x y ∨ SmallStep P.co y x)
    (hx : P.base x = t) (hy : P.base y = t)
    (n : ‖P.z y‖ ≤ L)
    (lo : L⁻¹ ≤ dist (P.z x) (P.z y))
    (hi : 4 * dist (P.z x) (P.z y) ≤ L) :
    ∃ r, Dash P L r t x y ∧ L⁻¹ ≤ r ∧ r ≤ L := by
  let d := dist (P.z x) (P.z y)
  have hd : 0 ≤ d := dist_nonneg
  change L⁻¹ ≤ d at lo
  refine ⟨4 * d, ⟨le_rfl, n, hi, ?_⟩, by linarith, hi⟩
  rcases h with ⟨_, f, hf, hc, e, g⟩ | ⟨_, f, hf, hc, e, g⟩
  · have sub : ball (P.z y) (4 * d + L⁻¹) ⊆ ball (P.z x) (16 * d) :=
      ball_subset_ball' (by rw [dist_comm]; linarith)
    subst t
    exact ⟨f, hf.mono sub, fun w hw => hc w (sub hw), e, g⟩
  · have sub : ball (P.z y) (4 * d + L⁻¹) ⊆ ball (P.z y) (16 * dist (P.z y) (P.z x)) := by
      rw [dist_comm]
      exact ball_subset_ball (by linarith)
    rw [← hy]
    exact ⟨f, hf.mono sub, fun w hw => hc w (sub hw), g, e⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Jet
