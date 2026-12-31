module

public import OAI.NumberTheory.Langlands.CompleteDef

/-! # Rank costs and null sequences -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Filter Topology

section

variable {C : TriCat.{0}} (P : Price C) {ι : Type*}

/-- Vanishing mass in a common phase range, in sequence indexing. -/
structure MassNull (X : ℕ → C) : Prop where
  bounded : P.Bounded X
  small : Tendsto (fun i => P.mass (X i)) atTop (𝓝 0)

/-- Localized cost at floor p. -/
def rcost (p : ℝ) {X Y : C} (f : X ⟶ Y) : ℝ := P.r p (C.coneObj f)

/-- Floor readings tending pointwise to zero. No phase bounds. -/
def RankNull (l : Filter ι) (X : ι → C) : Prop :=
  ∀ p, Tendsto (fun i => P.r p (X i)) l (𝓝 0)

def VanishingErrors (l : Filter ι) {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) : Prop :=
  ∀ p, Tendsto (fun i => P.rcost p (f i)) l (𝓝 0)

end

end OAI.NumberTheory.Langlands.Price
