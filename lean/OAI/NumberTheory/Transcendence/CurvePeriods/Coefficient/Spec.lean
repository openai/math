module

public import OAI.NumberTheory.Transcendence.Curves.PeriodDefs
public import OAI.NumberTheory.Transcendence.Curves.ShrinkSpec
public import OAI.NumberTheory.Transcendence.Curves.Paths.Quotient
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Loop comparison generation: statements

The ordinary part of prop:loop-field. The integration in the specification
of the comparison is directly the same nested integral as in the curve-period
definition, `wordIntegral`. We give generation both over qbar and over number
fields. Input affine curve via its coordinate ring.

The tangential and general connection results are addressed separately.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient

open Curves KaehlerDifferential TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {σ : k →+* ℂ}
variable {α : Type}

/-- Algebra isomorphism space. Parameter `n = j-1` (include length n). -/
abbrev Comparisons (x : Sol σ A) (α : Type) (n : ℕ) :=
  (ℂ ⊗[ℚ] LoopRing ℚ x n) ≃ₐ[ℂ] TWords ℂ α n

/-- On piecewise smooth loop classes, computed by nested integrals.
The letterforms may have arbitrary presentations `W`. -/
def Correct {x : Sol σ A} {n : ℕ} (ω : α → Ω[A⁄k])
    (C : Comparisons x α n) : Prop :=
  ∀ (W : α → List (A × A)), (∀ i, omegaExpr k (W i) = ω i) →
  ∀ (p : Path x x) (γ : ℝ → Sol σ A), PiecewiseSmooth γ →
    (∀ t : unitInterval, p t = γ t) → ∀ w : Word α n,
    (C (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n (Path.Homotopic.Quotient.mk p))).coeff w =
      wordIntegral (pullCoeff γ) (w.val.map W) 1

/-- Matrix in rational Betti and complex word-algebra bases. -/
def coefficients {x : Sol σ A} {n : ℕ} (C : Comparisons x α n)
    {ι κ : Type}
    (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)) : Matrix ι κ ℂ :=
  Matrix.of fun i j => d.repr (C (1 ⊗ₜ[ℚ] b j)) i

def OverQbar {ι : Type} {n : ℕ}
    (d : Module.Basis ι ℂ (TWords ℂ α n)) : Prop :=
  ∀ i w, (d i).coeff w ∈ qbar

/-- Input of regular forms presenting a basis for first de Rham cohomology. -/
def Ready (ω : α → Ω[A⁄k]) : Prop :=
  ∃ b : Module.Basis α k (HdR k A), ∀ i, b i = classOf k A (ω i)

/-- Entries contained, for *some* choice of such presentation
and of Betti and algebraic de Rham bases. -/
def Captured (x : Sol σ A) (n : ℕ) (F : IntermediateField qbar ℂ) : Prop :=
  ∃ (α : Type) (ω : α → Ω[A⁄k]), Ready ω ∧
  ∃ C : Comparisons x α n, Correct ω C ∧
  ∃ (ι κ : Type) (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)),
    OverQbar d ∧ ∀ i j, coefficients C b d i j ∈ F

/-- The ordinary field result. -/
structure LoopField : Prop where
  ready (k A : Type) [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) (σ : k →+* ℂ) :
    Module.Finite k (HdR k A) ∧ ∃ (α : Type) (ω : α → Ω[A⁄k]), Ready ω
  comparison {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) {α : Type} (ω : α → Ω[A⁄k]) (hw : Ready ω)
    {σ : k →+* ℂ} (x : Sol σ A) (n : ℕ) :
    Finite α ∧ Module.Finite ℚ (LoopRing ℚ x n) ∧
    ∃! C : Comparisons x α n, Correct ω C
  upper {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) {α : Type} (ω : α → Ω[A⁄k]) (hw : Ready ω)
    {σ : k →+* ℂ} (x : Sol σ A) (hx : ∀ f, x f ∈ qbar)
    (n : ℕ) (C : Comparisons x α n) (hc : Correct ω C)
    {ι κ : Type} (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)) (hd : OverQbar d) :
    ∀ i j, coefficients C b d i j ∈ periodField
  captured {k A : Type} [Field k] [CommRing A] [Algebra k A] [SmoothCurve k A]
    (h : GeoConn k A) {σ : k →+* ℂ} (x : Sol σ A) (hx : ∀ f, x f ∈ qbar) (n : ℕ) :
    Captured x n periodField
  numbers {k A : Type} [Field k] [NumberField k] [CommRing A] [Algebra k A]
    {σ : k →+* ℂ} (x : Sol σ A) (hx : ∀ f, x f ∈ Set.range σ) :
    ∀ f, x f ∈ qbar
  strict_curves (F : IntermediateField qbar ℂ) :
    (∀ (A : Type) [CommRing A] [Algebra qbar A] [SmoothCurve qbar A],
      GeoConn qbar A → ∀ c : ℝ → Sol (algebraMap qbar ℂ) A,
      (∀ f, ContDiff ℝ (WithTop.some ⊤) (fun s => c s f)) → PiecewiseSmooth c →
      (∀ f, c 0 f ∈ qbar) → (∀ f, c 1 f ∈ qbar) →
      ∀ w, wordIntegral (pullCoeff c) w 1 ∈ F) →
    periodField ≤ F
  lower (F : IntermediateField qbar ℂ) :
    (∀ (L : Line qbar), 2 ≤ (L.poles (algebraMap qbar ℂ)).card →
      ∀ (B : Cover L), GeoConn qbar B →
      ∀ x : Sol (algebraMap qbar ℂ) B, (∀ f, x f ∈ qbar) →
      ∀ n, Captured x n F) →
    periodField ≤ F
  lower_numbers (F : IntermediateField qbar ℂ) :
    (∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ)
      (L : Line k), 2 ≤ (L.poles σ).card →
      ∀ (B : Cover L), GeoConn k B →
      ∀ x : Sol σ B, (∀ f, x f ∈ Set.range σ) →
      ∀ n, Captured x n F) →
    periodField ≤ F

end OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient
