module

public import OAI.NumberTheory.Langlands.CompleteDef
public import OAI.NumberTheory.Langlands.Price.CompareDefs

/-!
# Pairing phase defect
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

variable {C D : TriCat.{0}} (P : Price C) (Q : Price D)

/-- One-sided phase defect: high tested against high. -/
def SendsHigh (F : C ⥤ D) (d : ℝ) : Prop :=
  ∀ ⦃p X⦄, P.High p X → Q.High (p-d) (F.obj X)

/-- One-sided phase defect: low tested against low. -/
def SendsLow (F : C ⥤ D) (d : ℝ) : Prop :=
  ∀ ⦃p X⦄, P.Low p X → Q.Low (p+d) (F.obj X)

universe u

variable {A : Type u} [Category* A] [Preadditive A] (F : C ⥤ A) (G : D ⥤ A)

/-- The phase defect in a pairing is at most the given number (strict
version). For `G` the identity this says `F` sends high phase bounds
(with the defect), and for `F` the identity it says `G` sends low bounds. -/
def PairBound (d : ℝ) : Prop :=
  ∀ ⦃p X Y⦄, P.High p X → Q.Low (p-d) Y → ∀ f : F.obj X ⟶ G.obj Y, f = 0

/-- Pairing compatibility with mass-null sequences (for summits). -/
structure PairNull : Prop where
  left ⦃X : ℕ → C⦄ (f : ∀ i, X i ⟶ X (i+1)) (Y) :
    P.Bounded X → Tendsto (fun i => P.mass (X i)) atTop (𝓝 0) →
    Function.Bijective (fun h : ∀ i, F.obj (X i) ⟶ G.obj Y =>
      fun i => h i - (F.map (f i) ≫ h (i+1)))
  right ⦃Y : ℕ → D⦄ (g : ∀ i, Y (i+1) ⟶ Y i) (X) :
    Q.Bounded Y → Tendsto (fun i => Q.mass (Y i)) atTop (𝓝 0) →
    Function.Bijective (fun h : ∀ i, F.obj X ⟶ G.obj (Y i) =>
      fun i => h i - (h (i+1) ≫ G.map (g i)))

end OAI.NumberTheory.Langlands.Price
