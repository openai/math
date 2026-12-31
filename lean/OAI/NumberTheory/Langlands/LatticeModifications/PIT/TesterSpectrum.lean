module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Amber

/-!
# Aggregate reader over masks

Each mask prices independently; all masks in a year use the same
lamp heart and depth, with cost factor profiled by inverse weight.
A spectrum allows operating each pick independently as an office,
but also reading the sum with cost factor of the common lamp.

Pick plates assigned year-and-mask-local. The zone plays no role in
the aggregate; one can take a different zone for each pick.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter Supply
open scoped Ac

/- Evaluate a packet from a price chart at one year. -/
section chart

variable {I : Type} {M : Machine I} {i : I} {a : Lamp (M.bench i)}

/-- Claim at one year. -/
def chartAtom (c : ∀ A, a.Cut (M.V i A))
    (t : Atom (M.N i) Grade) (r : Slip M i) : a.Cut (M.base i t) :=
  (a.eval.map (M.orient i t)).push
    (a.wr ((a.eye.map (r.map (word t))).push (c r.root)) t.aux)

def chartPacket (c : ∀ A, a.Cut (M.V i A))
    (p : Pkt (M.N i) Grade) (r : p.idx → Slip M i) :
    a.Cut (M.wire i p) :=
  Finset.univ.sup fun j =>
    (a.eval.map (M.into i p j)).push (chartAtom (a := a) c (p.term j) (r j))

theorem Plate.packet_chart {g : Lamps M} (P : Plate g) (p r) :
    P.packet i p r = chartPacket (a := g i) (P.cut i) p r :=
  rfl

end chart

variable {I D ι : Type}

abbrev Machine.Pick (M : Machine I) := ∀ i, M.Mask i

structure Spectrum (M : Machine I) (D : Type) where
  lamp : Lamps M
  weight (i) : M.Mask i → ℝ
  pos (i j) : 0 < weight i j
  chart (i) (j : M.Mask i) (d : D) (b : Bool) (A) : (lamp i).Cut (M.V i A)
  zone : Qty → D → Prop

namespace Spectrum

variable {M : Machine I} (b : Spectrum M D)

/-- Select one mask. -/
@[instance_reducible]
def pick (k : M.Pick) : Office M D where
  lamp i := { b.lamp i with
    factor := (b.lamp i).factor / b.weight i (k i)
    pos := div_pos (b.lamp i).pos (b.pos ..)
  }
  mask := k
  duo := {
    zone := b.zone
    cut d e := fun i => b.chart i (k i) d e
  }

abbrev cell (p : Sheet M.N D) (e : Bool) (i) (j) :=
  chartPacket (a := b.lamp i) (b.chart i j p.tag.yaw e)
    (p.box i) (Office.forms _ p.box i)

theorem pick_room (k : M.Pick) (p e i) :
    (b.pick k).room p e i = b.cell p e i (k i) :=
  rfl

/-- Aggregate raw ambient. -/
abbrev obj (p : Batch M.N) (i : I) :=
  bipro fun _ : M.Mask i => glow b.lamp p i

def map {p q : Batch M.N} (f : MX M p q) (i) :
    Mor (b.obj p i) (b.obj q i) :=
  bipro.map (f.glow b.lamp i)

/-- Aggregate room. -/
abbrev room (p : Sheet M.N D) (e : Bool) (i) :
    Sb (b.obj p.box i) :=
  Sb.prodPi (b.cell p e i)

abbrev ink := fun i => (b.lamp i).film

@[instance_reducible]
def ports (p : Sheet M.N D) : Ports b.ink :=
  fun i => ⟨b.obj p.box i, b.room p false i, b.room p true i⟩

/-- Aggregate reader. -/
@[instance_reducible]
def reader [Serre.Available.{0}] (U : UFrame I) : Reader M D where
  heart := amber U b.ink
  obj p := pixel U (b.ports p)
  map p q f := flash U (b.ports p) (b.ports q) (b.map f)

variable {K : Type} (pick : K → M.Pick)

@[instance_reducible]
def lease (s : Station I) : Passage M D where
  pass z p q f := ∀ k, ((b.pick (pick k)).lease s).pass z p q f

/-- Weight control. Checking on selections verifies maskwise uniformly. -/
structure Summable (U : UFrame I) : Prop where
  bounded : ∃ c, ∀ᶠ i in U.f, ∑' j, b.weight i j ≤ c
  split {P : (i : I) → M.Mask i → Prop} :
    (∀ k, ∀ᶠ i in U.f, P i (pick k i)) →
      ∀ᶠ i in U.f, ∀ j, P i j

/-- Hypotheses for the aggregate reader. -/
structure Laws [AddCommGroup D] (e : Edict M D ι) : Prop
    extends b.Summable pick e.st.U where
  pickLaws : ∀ k, (b.pick (pick k)).Laws e

end Spectrum

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
