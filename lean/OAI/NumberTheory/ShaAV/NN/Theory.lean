module
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaAV.Smooth.Arc
public import OAI.NumberTheory.ShaFiniteness.Pad.Defs

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace SAV

open OAI.NumberTheory.ShaFiniteness Filter MvPowerSeries

namespace AV

variable [NNData] (X : AV)

/-- Prescribe delta jets in weighted degree through `n*e`, using forms
of degree `n + jetSlack` with coefficients satisfying `S`. -/
def JetSurj (S : ℂ → Prop) : Prop :=
  ∀ (n : ℕ) (α : Fin X.g →₀ ℕ),
    ∃ f : MvPolynomial X.ι ℂ, f.IsHomogeneous (n + X.jetSlack) ∧
      (∀ i, S (f.coeff i)) ∧
      ∀ β, Finsupp.weight X.wt β ≤ n * X.e →
        coeff β (MvPolynomial.aeval (X.param.arc 0).coord f) = if β = α then 1 else 0

/-- Integral interpolation at a prime, uniformly in degree, jet and
field of definition (over each place where arc coefficients are integral). -/
def GoodJet (p : Nat.Primes) : Prop :=
  ∀ v : Pad p, (∀ j β, ‖v (coeff β ((X.param.arc 0).coord j))‖ ≤ 1) →
    ∀ F : Amb, X.Defined F → X.JetSurj (fun z => z ∈ F ∧ ‖v z‖ ≤ 1)

end AV

class NNTheory [NNData] : Prop where
  /-- Lower Hilbert bound. -/
  hilbert_lower (X : AV) (n : ℕ) :
    X.e * (n + X.g).choose X.g ≤ Module.finrank ℂ (X.forms (n + X.jetSlack))
  /-- Upper Hilbert bound. -/
  hilbert_upper (X : AV) (n : ℕ) :
    Module.finrank ℂ (X.forms n) ≤ X.e * (n + X.jetSlack + X.g).choose X.g
  /-- Chosen parameters are defined over any field of definition of the variety. -/
  param_defined (X : AV) {F : Amb} : X.Defined F → X.param.Defined F
  /-- Interpolation over a field of definition. -/
  jetSurj (X : AV) {F : Amb} : X.Defined F → X.JetSurj (· ∈ F)
  /-- Interpolation integral at a good place. -/
  eventually_goodJet (X : AV) [X.Algebraic] : ∀ᶠ p in cofinite, X.GoodJet p
  /-- Expansion at a regular center detects forms. -/
  detect {X : AV} (p : X.Params) {x : X} (hx : p.Reg x)
    {d : ℕ} {f : MvPolynomial X.ι ℂ} (hf : f.IsHomogeneous d)
    (h : MvPolynomial.aeval (p.arc x).coord f = 0) : X.ev f = 0

namespace AV
export NNTheory (hilbert_lower hilbert_upper param_defined jetSurj eventually_goodJet)
namespace Params
export NNTheory (detect)
end Params
end AV

end SAV
