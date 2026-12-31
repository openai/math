module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate
public import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Scenes for passive pulses

Specialist formalism to compare detection costs before and after
operations such as inserting a zero-price signed word.

`Movie` has just sources, targets, arrows and target cuts per cell.
On action: pull all those cuts back. On sight: charge a deficiency
from top for one level and a defect against the deep cut for the other.

`Ticket` specifies a size. In assessing an arrow of wires, divide by this size, charge its
kernel and cokernel; optionally pay for carrying target cuts.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Filter
open scoped Ac Topology ENNReal

/-- One year. -/
structure Movie {B : Bench} (p : Lamp B) (J : Type) where
  X : B.N
  Y : B.N
  run : J → Mor X Y
  target : J → Bool → p.Cut Y

namespace Movie

variable {B : Bench} {p : Lamp B} {J : Type}
variable (m : Movie p J)

/-- Right amplify. -/
abbrev blow (D : B.N) : Movie p J where
  X := m.X ⊗ₒ D
  Y := m.Y ⊗ₒ D
  run j := m.run j ▷ₐ D
  target j b := p.wr (m.target j b) D

variable [Finite J]

def test (b : Bool) : p.Cut m.X := by
  letI := Fintype.ofFinite J
  exact Finset.univ.inf fun j => (p.eval.map (m.run j)).pull (m.target j b)

def cost : ℝ :=
  p.ν (Sb.defect ⊤ (m.test false)) +
    p.ν (Sb.defect (m.test true) (p.deep _))

end Movie

variable {I : Type} {M : Machine I}

/-- Size chosen for tickets. -/
structure Ticket (I : Type) where
  U : UFrame I
  cash : I → ℝ
  pos (i : I) : 0 < cash i

namespace Ticket

variable (t : Ticket I) (L : Lamps M)
variable {X Y : Battery M}

/-- Annual movie score. -/
def score {J : Type} [Finite J] (m : ∀ i, Movie (L i) J) : ℝ≥0∞ :=
  limUnder t.U.f fun i => ENNReal.ofReal ((m i).cost / t.cash i)

def negligible (a : ∀ i, (L i).C) : Prop :=
  Tendsto (fun i => (L i).ν (a i) / t.cash i) t.U.f (𝓝 0)

/-- Vacancy. -/
def admits (f : ∀ i, Mor (X i) (Y i)) : Prop :=
  t.negligible L (fun i => ((L i).eval.map (f i)).ker.obj) ∧
    t.negligible L (fun i => ((L i).eval.map (f i)).range.quot)

/-- Cut coherence. -/
def carries (f : ∀ i, Mor (X i) (Y i)) (P : ∀ i, (L i).Cut (X i)) (Q : ∀ i, (L i).Cut (Y i)) :
    Prop :=
  let A := fun i => ((L i).eval.map (f i)).push (P i)
  t.negligible L (fun i => (A i).defect (Q i)) ∧
    t.negligible L (fun i => (Q i).defect (A i))

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
