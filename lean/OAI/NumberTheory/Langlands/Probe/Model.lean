module

public import OAI.NumberTheory.Langlands.Price.Distance
public import OAI.NumberTheory.Langlands.CompleteDef
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# An abstract probe price model (P4 windows:probes)

We will give intrinsic characterization by the small list of conditions
`Model`. Inputs:
* widths indexed by a finite type `ι`, dimensions `d`;
* a family of evaluations `Γ` from active to coefficient category at rational widths;
* one price `P` on the coefficient category;
* the proposed family `V` of prices on the active category.

A `View` has only one-sided bounds. `Priced` means for every complete `P`
there is a `Model`, and provides choice of such.

-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Topology

variable {ι : Type}

/-- Domain of pricing: upper half-planes. -/
def upper : Set (ι → ℂ) := {z | ∀ i, 0 < (z i).im}

/-- Angle at a price + width, phase units. -/
def angle (z : ℂ) (x : ℝ) : ℝ := Complex.arg (x + z) / Real.pi

/-- Width rational vector cast. -/
def real (x : ι → ℚ) : ι → ℝ := fun i => x i

variable [Fintype ι]

/-- Evaluation lower loss; recovery upper loss; small far right. -/
def right (d : ι → ℕ) (z : ι → ℂ) (x : ι → ℝ) : ℝ :=
  ∑ i, d i * angle (z i) (x i)

/-- Evaluation upper loss; recovery lower loss; small far left. -/
def left (d : ι → ℕ) (z : ι → ℂ) (x : ι → ℝ) : ℝ :=
  ∑ i, d i * (1 - angle (z i) (x i))

variable {C A : TriCat.{0}}

/-- Forward pricing data and estimates. Off the upper half-planes
`V` is irrelevant; for convenience we require complete default values. -/
structure View (d : ι → ℕ) (Γ : (ι → ℚ) → C ⥤ A)
    (P : Price A) (V : (ι → ℂ) → Price C) : Prop where
  exact (x) : TriCat.Exact (Γ x)
  complete (z) : (V z).Complete
  continuousOn : ContinuousOn V upper
  charge (X : C) :
    ∃ p : MvPolynomial ι ℂ, (∀ i, p.degreeOf i ≤ d i) ∧
      (∀ x : ι → ℚ, P.Z ((Γ x).obj X) = p.eval (fun i => (x i : ℂ))) ∧
      ∀ z ∈ upper, (V z).Z X = p.eval (-z)
  eval_ge {z p X} (hz : z ∈ upper) (x) :
    (V z).Ge p X → P.Ge (p - right d z (real x)) ((Γ x).obj X)
  eval_low {z p X} (hz : z ∈ upper) (x) :
    (V z).Low p X → P.Low (p + left d z (real x)) ((Γ x).obj X)
  eval_mass {z} (hz : z ∈ upper) (x) :
    ∃ K : ℝ, 0 < K ∧ ∀ X, P.mass ((Γ x).obj X) ≤ K * (V z).mass X

/-- Pricing model. -/
structure Model (d : ι → ℕ) (Γ : (ι → ℚ) → C ⥤ A)
    (P : Price A) (V : (ι → ℂ) → Price C) : Prop extends View d Γ P V where
  recover_ge {z p X} (hz : z ∈ upper) (y) :
    (∀ᶠ x in 𝓝 y, P.Ge p ((Γ x).obj X)) →
      (V z).Ge (p - left d z (real y)) X
  recover_low {z p X} (hz : z ∈ upper) (y) :
    (∀ᶠ x in 𝓝 y, P.Low p ((Γ x).obj X)) →
      (V z).Low (p + right d z (real y)) X
  recover_mass {z} (hz : z ∈ upper) :
    ∃ (s : Finset (ι → ℚ)) (K : ℝ), 0 < K ∧
      ∀ (X : C) (e : ℝ), 0 ≤ e → (∀ x ∈ s, P.mass ((Γ x).obj X) ≤ e) →
        (V z).mass X ≤ K * e

/-- Existence uniformly over coefficient prices. -/
def Priced (d : ι → ℕ) (Γ : (ι → ℚ) → C ⥤ A) : Prop :=
  ∀ P : {p : Price A // p.Complete}, ∃ V, Model d Γ P.val V

namespace Priced

variable {d : ι → ℕ} {Γ : (ι → ℚ) → C ⥤ A} (h : Priced d Γ)
  (P : {p : Price A // p.Complete})

/-- A choice (irrelevant on the pricing domain by uniqueness). -/
def price : (ι → ℂ) → Price C := (h P).choose

lemma model : Model d Γ P.val (h.price P) := (h P).choose_spec

/-- Also returning the completeness proof. -/
def run (z : ι → ℂ) : {p : Price C // p.Complete} :=
  ⟨h.price P z, (h.model P).complete z⟩

end Priced
end OAI.NumberTheory.Langlands.Probe
