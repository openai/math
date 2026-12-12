module

public import OAI.NumberTheory.Transcendence.Geo.SA.EffSpace
public import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Effective semialgebraic descriptions of derivatives

`esa_eff` rules for Fréchet differentiability at a point, and the
directional derivative and Fréchet derivative applied to a vector.
Besides deciding differentiability, one application is computing
the integrand after a change of variables.

To work in general spaces (not having fixed coordinates), we first
express the directional derivative via the limit definition; then
give a test for that map (as a function of the direction) being
a continuous linear map witnessing differentiability.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.esa

open Set Filter Topology


open Geo

section Lemmas

variable (K : Type) [NontriviallyNormedField K]
  {X Y : Type} [NormedAddCommGroup X] [NormedAddCommGroup Y]
  [NormedSpace K X] [NormedSpace K Y]

lemma diff_criterion (f : X → Y) (x : X) :
    DifferentiableAt K f x ↔
      let g := lineDeriv K f x
      (∀ a b, g (a+b) = g a + g b) ∧ (∀ (a : K) b, g (a • b) = a • g b) ∧
      Continuous g ∧
      Tendsto (fun y => ‖y-x‖⁻¹ * ‖f y - f x - g (y-x)‖) (𝓝 x) (𝓝 0) := by
  constructor
  · intro h
    rw [show lineDeriv K f x = ⇑(fderiv K f x) from funext (fun _ => h.lineDeriv_eq_fderiv)]
    exact ⟨map_add _, map_smul _, (fderiv K f x).continuous, hasFDerivAt_iff_tendsto.mp h.hasFDerivAt⟩
  · rintro ⟨ha, hs, hc, ht⟩
    exact ⟨⟨⟨⟨_, ha⟩, hs⟩, hc⟩, hasFDerivAt_iff_tendsto.mpr ht⟩

lemma lineDeriv_graph (f : X → Y) (x v : X) (y : Y) :
    lineDeriv K f x v = y ↔ HasLineDerivAt K f y x v ∨
      ((¬ ∃ y', HasLineDerivAt K f y' x v) ∧ 0 = y) := by
  constructor
  · rintro rfl
    by_cases h : LineDifferentiableAt K f x v
    · exact .inl h.hasLineDerivAt
    · exact .inr ⟨fun ⟨_, hy⟩ => h hy.lineDifferentiableAt,
        (lineDeriv_zero_of_not_lineDifferentiableAt h).symm⟩
  · rintro (h|⟨h, rfl⟩)
    · exact h.lineDeriv
    · exact lineDeriv_zero_of_not_lineDifferentiableAt (fun h' => h ⟨_, h'.hasLineDerivAt⟩)

end Lemmas

variable [ESABase]

local macro "VSPACE " K:ident X:ident ", " t:term : term =>
  `(ECODE $X, ALL [NormedAddCommGroup $X] [NormedSpace $K $X] [SACoord $X],
    spaceData $X ⟶ₑ saDist $X ⟶ₑ saAdd $X ⟶ₑ saNeg $X ⟶ₑ saSMul $K $X ⟶ₑ $t)

local macro "CALC " K:ident X:ident Y:ident ", " t:term : term =>
  `(ECODE $K, ALL [NontriviallyNormedField $K] [SACoord $K],
    spaceData $K ⟶ₑ saRing $K ⟶ₑ saInv $K ⟶ₑ
    VSPACE $K $X, VSPACE $K $Y, $t)

@[effect] theorem hasLineDeriv :
    Can (ECODE D, CALC K X Y,
      ALL f : D → X → Y, esa (fun z : D × X => f z.1 z.2) ⟶ₑ
      SAINPUT x v : D → X, SAINPUT y : D → Y,
      esa (fun d => HasLineDerivAt K (f d) (y d) (x d) (v d))) := by
  simp only [hasLineDerivAt_iff_tendsto_slope_zero]
  esa_eff

@[effect] theorem lineDeriv_apply :
    Can (ECODE D, CALC K X Y,
      ALL f : D → X → Y, esa (fun z : D × X => f z.1 z.2) ⟶ₑ
      SAINPUT x v : D → X,
      esa (fun d => lineDeriv K (f d) (x d) (v d))) := by
  eff_intro' D K X Y f x v
  eff_apply esa.of_graph
  · esa_eff
  · simp only [lineDeriv_graph]
    esa_eff

@[effect] theorem differentiableAt :
    Can (ECODE D, CALC K X Y,
      ALL f : D → X → Y, esa (fun z : D × X => f z.1 z.2) ⟶ₑ
      SAINPUT x : D → X,
      esa (fun d => DifferentiableAt K (f d) (x d))) := by
  simp only [diff_criterion]
  esa_eff

@[effect] theorem fderiv_apply :
    Can (ECODE D, CALC K X Y,
      ALL f : D → X → Y, esa (fun z : D × X => f z.1 z.2) ⟶ₑ
      SAINPUT x v : D → X,
      esa (fun d => fderiv K (f d) (x d) (v d))) := by
  classical
  eff_intro' D K X Y f x v
  esa_via fun d =>
    if DifferentiableAt K (f d) (x d) then lineDeriv K (f d) (x d) (v d) else 0
  · esa_eff
  · funext d
    split
    · exact DifferentiableAt.lineDeriv_eq_fderiv ‹_›
    · rw [fderiv_zero_of_not_differentiableAt ‹_›]; rfl

example : Can (INPUT n : ℕ, SAINPUT f : (Fin n → ℂ) → ℂ,
    esa (fun x => fderiv ℝ f x x) ∧ₑ esa (fun x => DifferentiableAt ℂ f x)) := by
  esa_eff

end OAI.NumberTheory.Transcendence.Effective.esa
