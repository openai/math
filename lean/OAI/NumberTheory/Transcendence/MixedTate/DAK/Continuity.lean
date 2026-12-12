module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.BaseChange
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Facts

/-!
# Continuity interface
-/

@[expose] public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open DAgm

/-- With directed union of fields, any motivic cohomology class lifts from some stage.
Allows even arbitrary choices of Tate comparison isomorphisms. -/
class Continuity : Prop where
  lift {k : Type} [Field k] [CharZero k] {I : Type} [Nonempty I]
      (K : I → Type) [∀ i, Field (K i)] (u : ∀ i, K i →+* k)
      (dir : Directed (· ⊆ ·) (fun i => Set.range (u i)))
      (cover : ∀ x, ∃ i, x ∈ Set.range (u i))
      (j : ℤ) (n : ℕ) (x : TGroup k j n) :
    ∃ i, ∀
      (a : (baseChange (Sp.map (u i))).obj ((𝟙_ (DAgm (K i)))⟦j⟧) ≅ (𝟙_ (DAgm k))⟦j⟧)
      (b : (baseChange (Sp.map (u i))).obj ((Q _).obj (Tpow (K i) n)) ≅ (Q k).obj (Tpow k n)),
      ∃ y : TGroup (K i) j n, x = a.inv ≫ (baseChange (Sp.map (u i))).map y ≫ b.hom

end OAI.NumberTheory.Transcendence.MixedTate.DAK
