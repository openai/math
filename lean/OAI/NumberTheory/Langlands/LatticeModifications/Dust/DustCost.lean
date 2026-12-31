module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Dust
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Positive
public import OAI.NumberTheory.Langlands.AbelBipro

/-!
# Tests for ordinary matrices and dust

* `Problem.null`: formal nullity for given cost.
* `Mill.square`: cube beginning with singletons; redundant pair orientations.
* `Mill.stack`: stacked arrow for the lower estimate derivative argument.
* `Weave.gate`: insertion of a signed multiplier, tested just at the
  retained assignment.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac
open Supply

variable {N : Ac.{0}}

def Problem.null {V E : Type} [Finite V] [Finite E] (P : Problem N V E) (c : Cost N) : ℝ :=
  c.loss P.d

variable {ι : Type}

/-- Oriented edge of a complete graph. -/
structure Edge (ι : Type) where
  lo : ι
  hi : ι
  ne : lo ≠ hi

def Edge.src (e : Edge ι) : Bool → ι
  | false => e.lo
  | true => e.hi

instance [Finite ι] : Finite (Edge ι) := by
  let f (e : Edge ι) := (e.lo,e.hi)
  refine Finite.of_injective f ?_
  rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
  cases h
  rfl

instance [Finite ι] : Fintype (Edge ι) := Fintype.ofFinite _

variable {α : Type} [Tensor N] [DecidableEq α]

namespace Mill

variable (m : Mill N α)

/-- Cube overlap problem for the first of the two multipliers. -/
def square (A : Finset α) (H : Finset (Finset α)) (j : ι → Finset α) :
    Problem N ι (Edge ι) where
  X i := m.term (A ∪ j i) H
  Y e := m.term (A ∪ j e.lo ∪ j e.hi) H
  src := Edge.src
  leg e k := m.emit _ _ H (j (e.src (!k))) false

/-- Stack of two arrows into the row object for the raised problem:
its own differential and a multiplier from the old row object. -/
def stack (A : Finset α) (H G : Finset (Finset α)) (j : Finset α) :
    Mor (bip (m.problem (A ∪ j) H G).col (m.problem A H G).row)
      (m.problem (A ∪ j) H G).row :=
  bip.desc (m.problem (A ∪ j) H G).d (bipro.map (fun _ => m.emit _ _ H j false))

def Light (r : N → ℝ) (F : Finset α) : Prop :=
  ∀ H, H ⊆ F.powerset → r (m.car H) = 1

end Mill

namespace Weave

variable (w : Weave N α)

def retain (c : Cell α) : Mor (w.v c) (w.term c.A c.G) :=
  w.coord c (Bits.top _)

/-- Gate: one assignment of insertion. -/
def gate (A : Finset α) (c : Cell α) (v : Spigot (w.v c)) :
    Mor (w.b.v A ⊗ₒ v.carrier)
      (w.b.v (A ∪ c.A) ⊗ₒ w.car c.G ⊗ₒ v.carrier) :=
  Insert.one (w.b.mul ..) (Insert.through (w.retain c) v.val)

/-- When the split model attains literal nullity. -/
def Sharp (c : Cost N) (F : Finset α) : Prop :=
  ∀ a : Cell α, a.Fits F → c.rank (w.v a) = (w.cell a).null c

end Weave

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
