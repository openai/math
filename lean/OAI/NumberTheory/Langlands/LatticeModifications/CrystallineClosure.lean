module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Crystalline
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Proof
import OAI.NumberTheory.Langlands.LatticeModifications.DMClosure

/-! # Closure: arithmetic and first part of orbit theorem -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Orbits
open AG

variable (p : ℕ) [Fact p.Prime] (n : ℕ) {E : Type}

theorem arithmetic_theorem [Fintype E] (σ : E ≃ E) : Arithmetic p n σ := by
  have := dm
  exact arithmetic p n σ

theorem orbit_part_one [Fintype E] (σ : E ≃ E) (w : List (Step n E)) :
    ∃ l₀ D, ∀ l ≥ l₀, ∀ (k : Type) [Field k] [CharP k p] [IsAlgClosed k],
      Crystalline p k σ w l D := by
  have a := arithmetic_theorem p n σ
  obtain ⟨D,s⟩ := a.safe w
  exact ⟨4*D+1,D,fun l h _ _ _ _ => crystalline a s h⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Orbits

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG

theorem basicMarkAPI (p : ℕ) [Fact p.Prime] (k : Type) [CommRing k]
    [ZeroCast k p] [PerfectRing k p] (n : ℕ) (E : Type) [Finite E] :
    BasicMarkAPI p k n E := by
  constructor
  intro σ w
  let := Fintype.ofFinite E
  obtain ⟨D,s⟩ := (Orbits.arithmetic_theorem p n σ).safe w
  exact ⟨D,s.mark⟩

namespace Concrete
attribute [scoped instance] basicMarkAPI
end Concrete

end OAI.NumberTheory.Langlands.LatticeModifications
