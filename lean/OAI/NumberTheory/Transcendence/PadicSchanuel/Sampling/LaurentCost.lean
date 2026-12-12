module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling.LaurentRows
public import OAI.NumberTheory.Transcendence.PadicSchanuel.PlaceComparison.LocalCoupling
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume

/-!
# Common cost of a Laurent matrix test

Both places use the same logarithmic radii multiplied by their
respective charges. At a fixed comparison radius, bound the local cost
by the common cost plus a matrix height term. Conversely, bound the common
cost by expected local costs optimized over phases. Additivity under
tensor products permits simultaneous lower bounds for different tests.

These estimates adapt the complex volume comparison to Laurent
polynomials.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling

open PeriodRelations Schanuel Presentation ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue Places PlaceComparison
open Tensor Tensor.Flat
open scoped Classical

variable {p : ℕ} [Fact p.Prime] [HasFullValueGroup]

namespace Power

/-- Temperature/height and move-rate penalty, at step-size `g`. -/
def penalty (t g c d N : ℝ) : ℝ :=
  t * c + 4*g * (Real.log d - Real.log N) + t^2/g * Real.log d

variable {J X : Type} {u : LocalPriceExtension p} {v : Profile} {t : ℝ}

def Radius (r : J → ℝ) (t : ℝ) (z : J → ℂˣ) : Prop :=
  ∀ j, ‖(z j : ℂ)‖ = Real.exp (r j / t)

def Radiusₚ (r : J → ℝ) (t : ℝ) (z : J → ℂˣ) : Prop :=
  ∀ j, ν (z j : ℂ) = Real.exp (r j / t)

def Realize (u : LocalPriceExtension p) (r : J → ℝ) (t : ℝ) (z : J → ℂˣ) : Prop :=
  ∀ j, (∃ x : ℂ_[p], ‖x‖ = Real.exp (r j / t)) → (z j : ℂ) ∈ Set.range u.ι

variable [Fintype J] [Fintype X]

def warm (A : Row J X) (h : ℝ) (s : Sample v t) (z : J → ℂˣ) : ℝ :=
  (A.eval s.σ.toAlgHom.toRingHom z).fee ⟨t, s.P, .east⟩ h

def warmₚ (A : Row J X) (h : ℝ) (s : PadicSample u v t) (z : J → ℂˣ) : ℝ :=
  Real.log (if _ : Nonempty X then
    s.P.ρ (A.portLayout.scene (Side.east.hub h) X) (vec (A.eval s.π z).mat)
  else 0) - h * Real.log (Fintype.card X)

end Power

open Power

structure Power (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile)
    (J : Type) [Fintype J] (r : J → ℝ) where
  fee : ∀ {X : Type} [Fintype X], Row J X → ℝ → ℝ
  anti {X : Type} [Fintype X] (A : Row J X) : Antitone (fee A)
  bdd {X : Type} [Fintype X] (A : Row J X) : BddBelow (Set.range (fee A))
  empty {X : Type} [Fintype X] [IsEmpty X] (A : Row J X) (h : ℝ) : fee A h = 0
  prod {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (A : Row J X) (B : Row J Y) (h : ℝ) :
    fee (A.prod B) h = fee A h + fee B h
  upper {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (s : Sample v t)
      {z : J → ℂˣ} (hz : Radius r t z)
      {c : ℝ} (hc : Laurent.Pays (.arch s.σ) c A.mat) :
    warm A h s z ≤ fee A h + t*c
  lower {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (b : JointMean μ.toLaw v t)
      {g d c : ℝ} (hg : 0 < g)
      (hx : Fintype.card X ≤ d)
      (hr : A.HasRoom d) (hc : Laurent.Paid μ.toLaw c A.mat)
      {f} (hf : SampleLogBounded f)
      (hf' : ∀ s z, Radius r t z → warm A h s z ≤ f s) :
    2 * fee A (h+2*g) - fee A h - penalty t g c d (Fintype.card X) ≤ b.arch f
  upperₚ {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (s : PadicSample u v t)
      {z : J → ℂˣ} (hz : Radiusₚ r t z)
      {c : ℝ} (hc : Laurent.Pays (ProductFormula.padicPlace s.σ) c A.mat) :
    warmₚ A h s z ≤ fee A h + t*c
  lowerₚ {X : Type} [Fintype X] [Nonempty X]
      (A : Row J X) (h : ℝ) {t : ℝ} (b : PadicJointMean μ u v t)
      {g d c : ℝ} (hg : 0 < g)
      (hx : Fintype.card X ≤ d)
      (hr : A.HasRoom d) (hc : Laurent.Paid μ.toLaw c A.mat)
      {f} (hf : PadicSampleLogBounded f)
      (hf' : ∀ s z, Radiusₚ r t z → Realize u r t z → warmₚ A h s z ≤ f s) :
    2 * fee A (h+2*g) - fee A h - penalty t g c d (Fintype.card X) ≤ b.paid f

/-- Common-price theorem. -/
def HasCommonLaurentCost : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] [HasFullValueGroup] (μ : ProductFormula.Law p) (u : LocalPriceExtension p) (v : Profile),
    v.Tight → Score.Conic v → PlaceComparison.HasLocalCouplings u v μ →
    ∀ (J : Type) [Fintype J] (r : J → ℝ), Nonempty (Power μ u v J r)

end OAI.NumberTheory.Transcendence.PadicSchanuel.Sampling
