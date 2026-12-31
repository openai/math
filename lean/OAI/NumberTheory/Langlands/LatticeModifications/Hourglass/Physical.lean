module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Checks
public import OAI.NumberTheory.Langlands.LatticeModifications.LatticeModificationsBadge

/-!
# The physical hourglass predicate

Compare genuinely paid evaluations of a cube:
one paid through physical rate of a leading badge of context Y,
one additionally marked as usual.
This interface is unary (fixed color).
Width compactness is on nominal current totals;
even irrational limiting widths are fine at this step.
The criterion for passage on the marked side is
separate; that can have its own scope.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Hourglass

open scoped Ac Topology
open Filter Supply PIT

set_option autoImplicit false

structure Hardware (I : Type) where
  col : Col
  base : I → Tokens → Badges
  slower : I → Badge → Badge → Prop
  rate : I → Badge → ℝ

variable {I : Type}

namespace Hardware

variable (l : Hardware I)

structure Front (s : Station I) (Y : I → Tokens) (β : I → Badge) : Prop where
  allowed : Allowed s.U s.K s.F Y
  spare : Spare s.U Y
  first : ∀ᶠ i in s.U.f, β i ∈ l.base i (Y i) ∧
    ∀ b ∈ l.base i (Y i), b ≠ β i → l.slower i b (β i)

def Pays (M : Machine I) (s : Station I) (β : I → Badge) (h : Battery M) :=
  Tendsto (fun i => (M.bench i).rank (h i) * l.rate i (β i)) s.U.f (𝓝 1)

/-- Domain for a packet. Bounds uniform through its terms. -/
structure Applies (M : Machine I) (s : Station I)
    (Y : I → Tokens) (β : I → Badge) (p : Batch M.N) : Prop where
  allowed : Allowed s.U s.K s.F p.use
  spare : Spare s.U p.use
  disjoint : ∀ᶠ i in s.U.f, Disjoint (Y i) (p.use i)
  behind : ∀ᶠ i in s.U.f, ∀ b ∈ l.base i (p.use i), l.slower i b (β i)
  term : ∀ᶠ i in s.U.f, ∀ j, deg (word ((p i).term j)) = ((p i).term j).g
  bound : ∃ c, ∀ᶠ i in s.U.f, weight M p i ≤ c
  positive :
    ∃ δ R : ℚ, 0 < δ ∧ ∀ᶠ i in s.U.f, ∀ j,
      let w := (Y i).width l.col + (word ((p i).term j)).width l.col
      δ ≤ w ∧ w ≤ R

end Hardware

variable {M : Machine I}

/-- Bare context; the entry tag e is arbitrary here. -/
def paid (M : Machine I) (Y : I → Tokens) (e : Entry I Idle) (h : Battery M) :
    Sheet M.N Idle :=
  ⟨.word Y h, e⟩

/-- Context with a faster stamp. -/
def marked (z : Stamp M) (Y : I → Tokens) (e : Entry I Idle) : Sheet M.N Idle :=
  z.sheet _ * paid M Y e (fun _ => tUnit _)

variable [Serre.Available.{0}]

def Bounded (U : UFrame I) (v : Viewer M) {n : ℕ} (X : Board M Idle n) : Prop :=
  ∀ u, (U.ranked _).ok (v.obj (X.obj u).box)

def PH (s : Station I) (v : Viewer M) (z : Stamp M) (l : Hardware I) : Prop :=
  ∀ {Y β h} (_ : l.Front s Y β) (_ : l.Pays M s β h) (e : Entry I Idle)
    {n : ℕ} (X : Board M Idle n),
    (∀ u, l.Applies M s Y β (X.obj u).box) →
      Bounded s.U v (X.wl (paid M Y e h)) ∧
      Bounded s.U v (X.wl (marked z Y e)) ∧
      ((v.reader s.U).Exact (X.wl (marked z Y e)) ↔
        (v.reader s.U).Exact (X.wl (paid M Y e h)))

end OAI.NumberTheory.Langlands.LatticeModifications.Hourglass
