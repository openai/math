module

public import OAI.NumberTheory.Langlands.CompleteDef

/-!
# Vertex weights: statement

P4 vertices:diagram.
-/

public section

namespace OAI.NumberTheory.Langlands.Price

open CategoryTheory Limits

/-- A positive weighted diagram price `P`, with respect to evaluations `F`
and prices `Q`. The `i`-th weight is of modulus `k i`, lifted argument
`α i` in half-turns. -/
structure Vertex {C : TriCat.{0}} {ι : Type} [Fintype ι] {D : ι → TriCat.{0}}
    (P : Price C) (Q : ∀ i, Price (D i)) (F : ∀ i, C ⥤ D i)
    (k α : ι → ℝ) (lo hi : ℝ) : Prop where
  exact (i) : TriCat.Exact (F i)
  complete : P.Complete
  pos (i) : 0 < k i
  range (i) : α i ∈ Set.Icc lo hi
  spread : hi-lo ∈ Set.Ico 0 1
  charge (X) : P.Z X = ∑ i, k i * ray (α i) * (Q i).Z ((F i).obj X)
  le_mass (X) : Real.cos (Real.pi * ((hi-lo)/2)) * ∑ i, k i * (Q i).mass ((F i).obj X) ≤ P.mass X
  mass_le (X) : P.mass X ≤ ∑ i, k i * (Q i).mass ((F i).obj X)
  high ⦃p X⦄ : P.High p X → ∀ i, (Q i).High (p-hi) ((F i).obj X)
  low ⦃p X⦄ : P.Low p X → ∀ i, (Q i).Low (p-lo) ((F i).obj X)
  of_high ⦃p X⦄ : (∀ i, (Q i).High (p-lo) ((F i).obj X)) → P.High p X
  of_low ⦃p X⦄ : (∀ i, (Q i).Low (p-hi) ((F i).obj X)) → P.Low p X
  single_high (i) ⦃X⦄ : (∀ j, j ≠ i → IsZero ((F j).obj X)) →
    ∀ p, P.High p X ↔ (Q i).High (p-α i) ((F i).obj X)
  single_low (i) ⦃X⦄ : (∀ j, j ≠ i → IsZero ((F j).obj X)) →
    ∀ p, P.Low p X ↔ (Q i).Low (p-α i) ((F i).obj X)

end OAI.NumberTheory.Langlands.Price
