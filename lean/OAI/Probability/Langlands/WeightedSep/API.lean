module

public import OAI.NumberTheory.Langlands.Separation.Normal
public import OAI.NumberTheory.Langlands.AF.Scales
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Weighted separation interface

From the normal slot lemma, we derive:
* separation with uniform thresholds in the categories where we can rescale;
* a singleton primitive (one request, cut conclusion) not needing rescalings;
* the full Weighted separation theorem (see `Weighted` for its conclusion).
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.WeightedSep

open NumberTheory.Langlands

open Filter Real Separation

universe u v

variable {C : Ac} [Abel C] [Measured C]

/-- The length-scaling ability used here. Follows e.g. from tensor and objects
of every positive length. -/
def Scalable (C : Ac) [Abel C] [Measured C] : Prop :=
  ∀ r > 0, ∃ f : AF C C, f.Scales r

variable [LengthComplete C]
  {I H : Type} [Finite I] [Finite H] {E : C}

/-- Switch of a cut (normalized rank distance). -/
def cutSwitch (U : Sb (copies I E)) : ℝ :=
  nrdist (U.replicate I) (U.tile (Equiv.prodComm I I))

variable [QLinear C]

/-- Displacement cost of a cut (normalized rank distance). -/
def cutDisp (g : MatIso (H × I) (H × I)) (U : Sb (copies I E)) : ℝ :=
  nrdist (U.replicate H) (g.onCut (U.replicate H))

/-- Uniform threshold for separation in scalable categories. -/
def Uniform (P : ClassPred) : Prop :=
  ∀ ε > 0, ∀ᶠ D in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → Scalable C → SepAt C D ε

/-- Single rational test, without rescaling. -/
def Primitive (P : ClassPred) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ D : ℕ in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C], P C →
      ∀ (I H : Type) [Finite I] [Finite H] [Nonempty H], Nat.card I = D →
        log (Nat.card H) ≤ δ * log D →
        ∀ g : MatIso (H × I) (H × I),
          ∃ E : C, 0 < len C E ∧ ∃ U : Sb (copies I E),
            0.4 ≤ cutSwitch U ∧ cutDisp g U ≤ ε

class Results : Prop where
  uniform {P : ClassPred.{u}} : UniformNormal P → Uniform P
  primitive {P : ClassPred.{u}} : UniformNormal P → Primitive P

/-- Full weighted separation conclusion, uniformly over scalable members of P.
`I` labels the family of requests; `p` are positive weights with sum at most
one (bound on every finite sum). -/
def Weighted (P : ClassPred.{u}) : Prop :=
  ∀ ε > 0, ∀ s : ℝ, 0 < s → s < 1/2 → ∀ᶠ D in atTop,
    ∀ (C : Ac) [Abel C] [Measured C] [LengthComplete C] [QLinear C],
      P C → Scalable C →
      ∀ (I : Type v) (r : I → SepReq (Fin D)) (p : I → ℝ),
        (∀ i, 0 < p i) → (∀ a : Finset I, ∑ i ∈ a, p i ≤ 1) →
        ∃ E : C, ∃ F : Score (Sb (copies (Fin D) E)),
          len C E = 1 / D ∧ F.InRange (-20) 20 ∧ F.nd2 0 ≤ 1 ∧
          1.40 ≤ F.switch ∧ nrk (F.gt 0) = 1/2 ∧ s ≤ cutSwitch (F.gt 0) ∧
          ∀ i, let x := log ((r i).k / p i) / log D
               (r i).disp F ≤ ε + 2 * √(x/(1+x)) ∧
                 cutDisp (r i).g (F.gt 0) ≤ ε + (2/π) * arctan (√x)

end OAI.Probability.Langlands.WeightedSep
