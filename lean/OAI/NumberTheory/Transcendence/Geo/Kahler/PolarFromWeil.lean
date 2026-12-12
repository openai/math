module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.PolarAPI
public import OAI.NumberTheory.Transcendence.Geo.An.Plots
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Integration
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormTwist

/-! # Polarization via the Weil action -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Betti

open AlgebraicGeometry Analytic

/-- Weil action on classes represented on smooth chains by closed forms
of pure type (complex coefficients). -/
def IsWeil (X : Type) [TopologicalSpace X] [Plots X]
    (C : ∀ i, Module.End ℂ (cohom ℂ X i)) : Prop :=
  ∀ [CManifold X] (p q : ℤ) (α : Form X), α.HasType p q → Form.d α = 0 →
    ∀ x, (restrictSmooth ℂ X).H (p+q) x = Form.integralClass (p+q) α →
      C (p+q) x = Complex.I ^ (p-q) • x

/-- The Weil action on forms suffices for polarization by a projective class. -/
def PolarFromWeil : Prop :=
  ∀ {S : Scheme.{0}} (s : S.pt ℂ)
    (C : ∀ X : SFT S, ∀ i, Module.End ℂ (cohom ℂ (X.pt s) i)),
    (∀ X : SFT S, Smooth X.π → IsProjective X.π → IsWeil (X.pt s) (C X)) →
    ∀ (ι : Type) [Finite ι],
      ∃ x, ProjectivePolarizing (ι := ι) s (fun X i => C X i) x

end OAI.NumberTheory.Transcendence.Betti
