module

public import OAI.Yamabe.Manifolds.Form.ExteriorDerivative
public import OAI.Yamabe.Manifolds.MeasuredManifold
public import OAI.Yamabe.Manifolds.Riemannian.MetricDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

namespace OAI

/-!
# A coercivity criterion for the sign line

The axis `l` represents the sign cover, as the pair {±ω} in two-forms.
No almost-Kähler inputs are needed to *state* the condition.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace Yamabe.Localization

open Manifolds Set Filter MeasureTheory
open scoped Topology Yamabe.NormedInstances

venues X E

/-- A sign signal and its error density.

`f` can be evaluated at a lift to the sign cover; `s` is its square.
The error controls derivative energy and, near zero, `s`.
Fields are cut off in `U` (intended open). -/
structure SignTest (g : Riemannian X) (U : Set X) (l : X → Set (Alternating E ℝ 2))
    (f : X → Alternating E ℝ 2 → ℝ) (s e : X → ℝ) : Prop where
  continuous_s : Continuous s
  tsupport_s : tsupport s ⊆ U
  continuous_e : Continuous e
  tsupport_e : tsupport e ⊆ U
  e_nonneg : ∀ x, 0 ≤ e x
  sq : ∀ x ∈ U, ∀ z ∈ l x, f x z ^ 2 = s x
  neg : ∀ x ∈ U, ∀ z ∈ l x, f x (-z) = - f x z
  near : ∀ x, s x ≤ 1 / 4 → s x ≤ e x
  eval : ∀ x ∈ U, ∀ w : Form X ℝ 2,
    ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ w x →
    (∀ᶠ y in 𝓝 x, w y ∈ l y) →
    let h := fun y => f y (w y)
    SmoothAt 1 h x ∧ ∀ v, diff h x v ^ 2 ≤ g x v v * e x

/-- Nonlinear Poincaré inequality for sign tests with small error budget. -/
def SignInequality (g : Riemannian X) (U : Set X) (l : X → Set (Alternating E ℝ 2)) (C δ : ℝ) :
    Prop :=
  ∀ f s e, SignTest g U l f s e →
    (∫ x, e x ∂g.volumeMeasure) ≤ δ →
    (∫ x, s x ∂g.volumeMeasure) ≤ C * ∫ x, e x ∂g.volumeMeasure

variable {g : Riemannian X} {U : Set X} {l : X → Set (Alternating E ℝ 2)} {C C' δ δ' : ℝ}

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem SignInequality.mono (h : SignInequality g U l C δ)
    (hC : C ≤ C') (hd : δ' ≤ δ) : SignInequality g U l C' δ' := by
  intro f s e t he
  exact (h f s e t (he.trans hd)).trans
    (mul_le_mul_of_nonneg_right hC (integral_nonneg t.e_nonneg))

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] in
theorem SignInequality.empty : SignInequality g ∅ l C δ := by
  intro f s e t _
  have hs := tsupport_eq_empty_iff.mp (t.tsupport_s.antisymm (empty_subset _))
  have he := tsupport_eq_empty_iff.mp (t.tsupport_e.antisymm (empty_subset _))
  simp [hs, he]

end Yamabe.Localization

end

end OAI
