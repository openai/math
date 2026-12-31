module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value

/-!
# Seed transport along a scope

We use the seed inventory of **all** single grains. But a specialization may
not directly process an arbitrary seed; rather it has to process the full
subgraph obtained by only allowing spectator wires from a given palette (`K`).
The spectator palette may even be changed for other specializations.

`Lot` is the low-level data participating in this, before attaching scenes.
`Admits`: a few technicalities saying the output seeds/arrows are
included in the seed graph at the next station. Then we can propose outputs.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory Filter DG PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D]

structure Lot (K : Ac.{0}) [Tensor K] (I : Type) where
  M : Machine I
  v : Viewer M
  wires : ∀ i, TFun K (M.N i)
  hedge : Hedge M

namespace Lot

variable (x : Lot K I)

abbrev U := x.hedge.st.U

abbrev H (i : I) := (x.v.lamp i).H

@[instance_reducible] def rod (i : I) : Rod K Grade :=
  ⟨x.M.bench i, x.H i, (x.v.lamp i).eye, x.wires i, x.M.R i⟩

abbrev grove := x.hedge.grove

abbrev seeds (eff : D → Prop) := x.grove.seeds eff

@[instance_reducible]
def grain (c : Grain (fun _ : I => K)) : Grain x.M.N :=
  ⟨c.w,c.width,fun i => x.wires i (c.aux i)⟩

/-- Inventory restricted to auxiliaries in K. -/
@[instance_reducible]
def core : Grove x.M where
  hedge := x.hedge
  V := {c : Grain (fun _ => K) // x.hedge.Grown (x.grain c)}
  grain c := x.grain c

@[instance_reducible]
def includeGraph : Graph.Map x.core.graph x.grove.graph where
  obj c := ⟨_,c.property⟩
  map f := f

@[instance_reducible]
def take (eff : D → Prop) : Graph.Map (x.core.seeds eff) (x.seeds eff) :=
  x.includeGraph.box (Graph.Map.id _)

abbrev Peg (c : Grain (fun _ : I => K)) :=
  ∀ i, (x.rod i).peg (c.atom i)

def pure {c} (p : x.Peg c) : Shoot x.M (x.grain c) (x.grain c) :=
  fun i => (x.rod i).pure (c.atom i) (p i)

abbrev Arrow (c d : Grain (fun _ : I => K)) :=
  x.hedge.Arrow (x.grain c) (x.grain d)

end Lot

/-- Repeat the same data after expanding each year into its fiber. -/
@[instance_reducible]
def rep (π : J → I) (c : Grain (fun _ : I => K)) : Grain (fun _ : J => K) :=
  ⟨c.w ∘ π, c.width, fun j => c.aux (π j)⟩

section admit

variable [Serre.Available.{0}]

structure Projector (x : Lot K I) (y : Lot K J) (b : x.U.Branch y.U) where
  scope : Scope x.rod b y.rod

namespace Projector
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U} (P : Projector x y b)

/-- A specialization issue with this scope (the underlying datum of `Admits`).
NB: `Shares` below captures issues with common denominators, needed for
composition, whereas for issuing once we need only an issue for each arrow. -/
structure Sale {c d} (f : x.Arrow c d) where
  peg : y.Peg (rep b.base c)
  legal : y.hedge.Legal (y.pure peg)
  num : y.Arrow (rep b.base c) (rep b.base d)
  sail : P.scope.Sail c.atom d.atom f.shoot peg num.shoot

abbrev Sale.den {P : Projector x y b} {c d} {f : x.Arrow c d} (a : P.Sale f) :
    y.Arrow (rep b.base c) (rep b.base c) :=
  ⟨_,a.legal⟩

structure Admits : Prop where
  grown (c : x.core.V) : y.hedge.Grown (y.grain (rep b.base c.val))
  sale (c d : x.core.V) (f : x.Arrow c.val d.val) : Nonempty (P.Sale f)

def Shares : Prop :=
  ∀ (c d : x.core.V) (f : x.Arrow c.val d.val) (p : x.Peg c.val),
    x.hedge.Legal (x.pure p) →
      ∃ (a : P.Sale f) (q : y.Peg (rep b.base c.val)),
        y.hedge.Legal (y.pure q) ∧ P.scope.Peg c.val.atom p a.peg q

@[instance_reducible]
def Admits.image {P : Projector x y b} (h : P.Admits) (c : x.core.V) : y.core.V :=
  ⟨rep b.base c.val,h.grown c⟩

end Projector
end admit

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
