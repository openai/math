module

public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Statement
public import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Precision
import OAI.NumberTheory.Langlands.LatticeModifications.Orbits.Lifts
import OAI.NumberTheory.Langlands.LatticeModifications.OrbitsCharge

/-! # Orbit theorem, part 1 -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [IsAlgClosed k]
    {n : ℕ} {E : Type} [Fintype E] {σ : Equiv.Perm E}
    {w : List (Step n E)} {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

namespace Orbits

lemma Arithmetic.safe (a : Arithmetic p n σ) (w : List (Step n E)) :
    ∃ D, Safe p σ w D := a.estimates w.length

lemma crystalline (a : Arithmetic p n σ) {D l : ℕ}
    (s : Safe p σ w D) (hl : 4*D < l) :
    Crystalline p k σ w l D where
  pos := by omega
  lifts := exists_represents (by exact_mod_cast (show 0 < l by omega))
  neutral h := h.neutral a
  closed := s.closed hl
  basic h := (h.basic_iff s hl).symm
  bounded h hx := (h.estimates s).trivialize ((h.basic_iff s hl).mp hx)
  precision h hb q := h.precision s hl hb q

end Orbits
end OAI.NumberTheory.Langlands.LatticeModifications
