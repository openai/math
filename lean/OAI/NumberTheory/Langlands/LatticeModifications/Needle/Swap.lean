module

public import OAI.NumberTheory.Langlands.LatticeModifications.Needle.Key
public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart

/-!
# Re-issuing a mill

Change only the ambient grain rotors, keeping the ordinary quotient
chart fixed. Trivial rebuilt chart exposes the receiver mill.
A repair upgrades the receiver mill to a weave with strict kernels.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Needle

open scoped Ac
open Dust

variable {K N : Ac.{0}} [Tensor K] [Tensor N]

/-- Specify a new mill on a fixed book. -/
structure Swap (m : Mill K Badge) where
  rotors : RotorSet fun j => bip (m.b.v j) (m.b.v j)

variable {m : Mill K Badge} {G : TFun K N}

def Swap.issue (s : Swap m) : Mill K Badge := ⟨m.b,s.rotors⟩

/-- Reuse the ordinary chart (ignores signed data). -/
def Swap.serve (s : Swap m) (g : Chart m G) : Chart s.issue G :=
  ⟨g.base,fun _ => Slice.full _⟩

structure Repair (g : Chart m G) extends Swap m where
  key : Key toSwap.issue
  slice (c : Cell Badge) : Slice ((toSwap.serve g).mill.cell c).col

def Key.cast (g : Chart m G) (k : Key m) : Key g.mill :=
  ⟨fun H j => G.map (k.e H j)⟩

variable {g : Chart m G}

abbrev Repair.mill (r : Repair g) := (r.serve g).mill

def Repair.weave (r : Repair g) : Weave N Badge where
  toMill := r.mill
  v c := (r.slice c).v
  inc c := (r.slice c).up
  retract c := (r.slice c).down

def Repair.select (r : Repair g) : Key r.mill := r.key.cast (r.serve g)

/-- The reissued mill respects old rotors literally. -/
structure Swap.Keeps (s : Swap m) (D : Finset Badges) : Prop where
  carrier : Book.Agrees D s.issue.r.book m.r.book
  turn {H} : H ⊆ D → ∀ j ∈ H, ArrowEq (s.rotors.turn H j) (m.r.turn H j)

/-- Reuses the old signed data literally when all grains are old. -/
structure Repair.Again (r : Repair g) (B : Badges) (D : Finset Badges) : Prop where
  inc {c : Cell Badge} : c.Fits B → c.G ⊆ D →
    ArrowEq (r.weave.inc c) (g.weave.inc c)
  retract {c : Cell Badge} : c.Fits B → c.G ⊆ D →
    ArrowEq (r.weave.retract c) (g.weave.retract c)

end OAI.NumberTheory.Langlands.LatticeModifications.Needle
