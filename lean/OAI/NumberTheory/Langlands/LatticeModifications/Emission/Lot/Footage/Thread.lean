module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
public import OAI.NumberTheory.Langlands.LatticeModifications.DapClip

/-!
# Clipping the core
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot

open _root_.CategoryTheory DG PIT Filter
open scoped Ac


variable {K : Ac.{0}} [Tensor K] {I L : Type} {x : Lot K I}
variable {W : UFrame L} {Z : L → Type} {π : ∀ i, Z i → I}

/-- Footage: sample layout of a lot. -/
structure Footage (x : Lot K I) (W : UFrame L) {Z : L → Type} (π : ∀ i, Z i → I) where
  hedge (i) : Hedge (x.M.retake (π i))

namespace Footage
variable (f : Footage x W π)

abbrev clips : Clippings W x.M π := ⟨x.hedge,f.hedge⟩

@[instance_reducible]
def row (i) : Lot K (Z i) where
  M := x.M.retake (π i)
  v := ⟨fun j => x.v.lamp (π i j), fun j => x.v.mask (π i j)⟩
  wires j := x.wires (π i j)
  hedge := f.hedge i

/-- Clipped global-wire core. -/
structure Thread where
  seed : x.core.V
  width : L → Supply.Col → ℚ
  eligible : f.clips.Eligible (x.grain seed.val) width

@[instance_reducible]
def part : Grove x.M :=
  ⟨x.hedge,f.Thread,fun i => x.grain i.seed.val⟩

@[instance_reducible]
def inCore : Graph.Map f.part.graph x.core.graph :=
  ⟨Thread.seed,fun e => e⟩

@[instance_reducible]
def inClip : Graph.Map f.part.graph f.clips.grove.graph :=
  ⟨fun v => ⟨_,v.seed.property,v.width,v.eligible⟩,fun e => e⟩

variable {D : Type} [AddCommGroup D] (e : D → Prop)

def toCore : Graph.Map (f.part.seeds e) (x.core.seeds e) :=
  f.inCore.box (.id _)

def toClip : Graph.Map (f.part.seeds e) (f.clips.grove.seeds e) :=
  f.inClip.box (.id _)

def toSeed : Graph.Map (f.part.seeds e) (x.seeds e) :=
  (f.inCore.comp x.includeGraph).box (.id _)

end Footage
end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot
