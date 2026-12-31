module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Scale
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfile

/-!
# Mesh fee budget

Part of P8 shared pressure geometry. One pixel system (finite measurable
partition, called a mesh). The assumption `Pixel.Budget` lets us calculate
with ANY pulses and slots split by mesh pieces or additional time cuts, sitting
inside short bands. Energy *in total*, so refinements involving exponentially
many pieces needn't carry a multiplicative loss.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open _root_.MeasureTheory

/-- The shape for a box, using a specified ranking. -/
def box (K : Sky) (s : Side) (b : Box) : Shape K where
  side := s
  thick := b.profile

/-- The address mesh. -/
structure Pixel (K : Sky) where
  Addr : Type
  [finite : Fintype Addr]
  tag : K.Z → Addr
  borel : ∀ i, MeasurableSet {z | tag z = i}

attribute [instance] Pixel.finite

namespace Pixel

variable {K : Sky} (C : Pixel K)

/-- Restrict box/shape to a pixel. -/
def cell (X : Shape K) (i : C.Addr) : Shape K where
  side := X.side
  thick := X.thick.restrict (C.borel i)

lemma partition (X : Shape K) : X.Partition (C.cell X) where
  side _ := rfl
  mask i := Filter.Eventually.of_forall fun z => by
    by_cases h : C.tag z = i <;> simp [cell, h]
  ae := Filter.Eventually.of_forall fun z => by
    classical
    rw [Fintype.sum_eq_single (C.tag z)]
    · simp [cell]
    · intro i h; simp [cell, Ne.symm h]

end Pixel

/-- `x` and `y` have the same time cell for cuts `s`. -/
def Together (s : Finset ℝ) (x y : ℝ) : Prop :=
  ∀ c ∈ s, x ≤ c ↔ y ≤ c

theorem Together.weaken {t s : Finset ℝ} {x y} (h : Together s x y)
    (ht : t ⊆ s) : Together t x y :=
  fun c hc => h c (ht hc)

namespace Pixel

variable {K : Sky} (C : Pixel K)

/-- Shape painted by pixel and time cuts inside a box. -/
structure Piece (b : Box) (s : Finset ℝ) (X : Shape K) : Prop where
  inside (z) : X.thick z ≤ b.profile z
  same {z z' : K.Z} : z.1.toAdd ∈ b.band.region → z'.1.toAdd ∈ b.band.region →
    C.tag z = C.tag z' → Together s z.1.toAdd z'.1.toAdd →
    X.thick z = X.thick z'

/-- Total energy budget for any collection of disjoint (pointwise) pieces. -/
def Budget (S : Scale) (R : ℝ) : Prop :=
  ∀ (b : Box), S.d ≤ b.band.len → ∀ (s : Finset ℝ),
  (s.card : ℝ) ≤ Real.exp (S.M ^ 250) →
  ∀ {ι : Type} [Fintype ι] (X : ι → Shape K), (∀ i, C.Piece b s (X i)) →
    Pairwise (fun i j => ∀ z, (X i).thick z = 0 ∨ (X j).thick z = 0) →
    (∀ i, (X i).Regular) ∧
    ∑ i, (X i).energy ≤ R * b.mass * b.age * b.band.lower

end Pixel
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
