module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Flight
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Rack

/-!
# Flight from panels

A particularly simple schedule: n rails, length one, refined
into k! chips on each rail. Exactly one mode. This also works
for issuing matched flights: the dust of chips can be matched
and then fed through the panel.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open PIT Supply Cube

abbrev Pin (n k : ℕ) := Fin n × Fin k.factorial

/-- The chips for an axis. -/
def stripe {n} (k : ℕ) (j : Fin n) : Finset (Pin n k) :=
  ({j} : Finset _) ×ˢ Finset.univ

abbrev Pump {N : Ac.{0}} [Tensor N] (r : Graded N Grade) (n k : ℕ) :=
  Panel r (Pin n k) Unit

variable {n : ℕ}

def stripes (k : ℕ) (v : Vtx n) : Finset (Pin n k) :=
  Finset.univ.filter fun j => v j.1

variable {I : Type} {M : Machine I}

/-- Installing panels. -/
def fly (k : I → ℕ) (P : ∀ i, Pump (M.R i) n (k i)) : Flight M n where
  q i := ((P i).rack (fun _ => ())).hop (stripes (k i))
  Y j i := (P i).bag (stripe (k i) j)
  f j := fun i => (P i).steer () (stripe (k i) j)

/-- Single-role reserve. -/
structure Lanelet (s : Station I) (d : Roles I) (E : I → Tokens) : Prop
    extends Usage s.U s.K s.F d E where
  single : ∃ j : I → ℕ, ∀ᶠ i in s.U.f, ∀ t ∈ E i, t.addr.role = j i

/-- Chips in one year. -/
structure Plan (K : Kit) (F : Face) (w : Qty) (mark : Option ℕ) (E : Tokens)
    {k : ℕ} (word : Pin n k → Tokens) : Prop where
  chip (j) : Forge.Chip w mark K F E k (word j)
  disj : Pairwise (fun j l => Disjoint (word j) (word l))

/-- Material available. -/
structure Materials (s : Station I) (w : Qty) (mark : Option ℕ)
    (E : I → Tokens) {k : I → ℕ} (P : ∀ i, Pump (M.R i) n (k i)) : Prop where
  plan : ∀ᶠ i in s.U.f, Plan (s.K i) s.F w mark (E i) (P i).word
  rank : ∀ᶠ i in s.U.f, ∀ j, (M.bench i).rank ((P i).spark j ()).carrier = 1

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
