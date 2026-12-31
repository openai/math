module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.WindowLower

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Reckoner

open CategoryTheory.Langlands

open Filter
open scoped Ac

set_option autoImplicit false

variable {I : Type} [GenericKit.{0}] {C : Ac.{0}}
  [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {X : I → Type}

variable (U : UFrame I) (c : Capsule (fun _ => C) X)

/-- The saturated evaluation at height h inside a width w window (intended h ≤ w). -/
def buoy (i : I) (k : Sb (gen C (c.bundle i))) (w h : ℝ) :
    Sb (win w (c.bundle i)) :=
  genRed w k ⊓ Depths.K h _

/-- Offers. A setting d permits offers this tall if 'long'. -/
structure Helm where
  Setting : Type
  long : I → Setting → ℝ → Prop
  offer (i : I) (x : X i) (d : Setting) (w h : ℝ) : Sb (win w (c.bundle i))

def Helm.flood {c : Capsule (fun _ => C) X} (P : Helm c)
    {i : I} {N : ℕ} (x : Fin N → X i) (d : P.Setting) (w h : ℝ) :
    Sb (win w (c.bundle i)) :=
  Finset.univ.sup fun j => P.offer i (x j) d w h

/-- The saturation claim: for every height (even volatile!), inside every window as tall.

* A finite array can use any poses, subject only to tier before limit and budget before
  limit (#poses × mass/unit).
* Thus any sparse offer array join is contained in the saturated evaluation (negligible
  gap in height × unit).
* Lower: to each requested positive accuracy, **one anchored array** for all heights,
  recovering that evaluation by the join (gap absorbed into the requested fraction
  of max(height,1) × unit).
* Offers calibrated at any admissible setting.

Explicit quantifiers so one can combine e.g. the duration prescriptions simultaneously. -/
structure HighWater
    (P : Helm c) (k : ∀ i, Sb (gen C (c.bundle i)))
    (all : ℕ → ∀ i, X i → Prop) {Region : Type}
    (anchor : Region → ∀ i, X i → Prop) : Prop where
  covers (n : ℕ) (B ε : ℝ) : 0 < ε → ∀ᶠ i in U.f, ∀ (N : ℕ) (x : Fin N → X i),
    (∀ j, all n i (x j)) → N * c.mass i ≤ B * c.unit i →
    ∀ w h d, 0 < h → h ≤ w → P.long i d h →
      gap (P.flood x d w h) (buoy c i (k i) w h) ≤ ε * c.unit i * h
  recovers (ε : ℝ) : 0 < ε → ∃ n R B, ∀ᶠ i in U.f, ∃ (N : ℕ) (x : Fin N → X i),
    (∀ j, all n i (x j) ∧ anchor R i (x j)) ∧ N * c.mass i ≤ B * c.unit i ∧
    ∀ w h d, 0 < h → h ≤ w → P.long i d h →
      gap (buoy c i (k i) w h) (P.flood x d w h) ≤ ε * c.unit i * max h 1

end OAI.NumberTheory.Langlands.LatticeModifications.Reckoner
