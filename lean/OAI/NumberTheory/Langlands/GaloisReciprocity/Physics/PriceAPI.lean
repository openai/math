module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Price
public import OAI.NumberTheory.Langlands.EN.Fee
public import OAI.NumberTheory.Langlands.EN.Shift

/-!
# Interface to passive price calculations

Forward impulse acts with a column shear, two-cycle on source word, then
translation on hidden words. Price inequalities here on any single screen:
no active geometry. Exact, except a quadratic-over-radius allowance on charge.
After projection to another surface flag they will be used with negligible errors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open Fwd EN

variable {S : Static} (C : Climate S)

/-- Passive product price of an additive shear (cf. `Noise.signal`). -/
def shearFee {W : Type} [Finite W] [CommRing W] (c : W) (x z : State C.G (WordLab W)) : ℝ :=
  temp W ^ 2 * fee (shear (.ofFinite W) ⟨(c * ·), trivial⟩) x z

variable {W : Type} [Finite W] [CommRing W]
variable {υ : Type} [Fintype υ] {A : Alphabet} (p : Port (GroupLab W υ) A)

/-- Keep using the hidden port after adjoining a word. -/
abbrev keeps : Port (GroupLab W υ) (A.prod (WordLab W)) :=
  p.trans (.left _ _)

/-- Shear subtracting column times new source from the hidden register. -/
def tug (r : υ → W) : (A.prod (WordLab W)).Gate (A.prod (WordLab W)) :=
  ⟨{ toFun w := (p.put w.1 (p.get w.1 - (show W from w.2) • r), w.2)
     invFun w := (p.put w.1 (p.get w.1 + (show W from w.2) • r), w.2)
     left_inv w := by simp
     right_inv w := by simp }, trivial⟩

/-- Test against the cold hidden endpoint. -/
def charge (X : Screen S) (y : X.Flag A) : ℝ :=
  y.pair (X.play (C.tag p (-temp W)))

/-- Full impulse on one screen. -/
def strike (X : Screen S) (y : X.Flag A) (x : State C.G (WordLab W)) (r : υ → W)
    (R Δ : ℝ) : X.Flag (A.prod (WordLab W)) :=
  X.run (tug p r).port (X.adjoin y (gas W C x))
    + X.play (C.tag (.right _ _) (-R * temp W))
    + X.play (C.tag (.right _ _) (R * temp W))
    + X.play (C.tag (keeps p) (Δ * temp W))


/-- Price inequalities on one screen. -/
structure Priced (X : Screen S) : Prop where
  nonneg (b) (y) (x) (r) : 0 ≤ price C p b X y x r
  zero (b) (y) (x) : price C p b X y x 0 = 0
  stack_nonneg (b) (y) {ι : Type} [Fintype ι] (x) (r : ι → υ → W) :
    0 ≤ stackPrice C p b X y x r
  stack_le (y) {ι : Type} [Fintype ι] {x : State C.G (GroupLab W ι)}
      {z : ι → State C.G (WordLab W)}
      (h : ∀ i, SplitOff (wireCoord W i) (z i) x) (r) :
    stackPrice C p .low X y x r ≤ ∑ i, price C p .low X y (z i) (r i)
  combine (y) (x z) (c : W) (r s : υ → W) :
    price C p .low X y z (r - c • s)
      ≤ price C p .low X y z r + price C p .low X y x s + X.rank * shearFee C c x z
  cost (y) (x z) (r s : υ → W) {R Δ} (hR : 0 < R) (hΔ : 0 ≤ Δ) :
    price C (keeps p) .low X (strike C p X y x r R Δ) (warm z Δ) s
      ≤ price C p .low X y z s + X.rank * shearFee C (-(s ⬝ᵥ r)) x z
  energy (y) (x) (r : υ → W) {R Δ} (hR : 0 < R) (hΔ : 0 ≤ Δ) :
    let z := strike C p X y x r R Δ
    let d := X.rank * (Fintype.card υ : ℝ)
    let E := dist y 0 ^ 2 + X.rank * dist (gas W C x) 0 ^ 2
    let Q := charge C p X y + price C p .high X y x r - E / (2 * R)
    Q - d * Δ ≤ charge C (keeps p) X z ∧
      dist z 0 ^ 2 ≤ E - 2 * Δ * Q + d * Δ^2
  seed (z) (r : υ → W) {t u} (ht : 0 < t) (hu : 0 ≤ u) :
    price C p .low X (X.play (C.tag p (t * temp W))) (warm z (-u)) r
      ≤ X.rank * (2 * dist (gas W C z) 0 ^ 2 / t)

class PriceAPI : Prop where
  get {S : Static} {C : Climate S} (h : C.Valid)
      {W : Type} [Finite W] [CommRing W] [Nontrivial W]
      {υ : Type} [Fintype υ] {A} (p : Port (GroupLab W υ) A) (X : Screen S) :
    Priced C p X

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
