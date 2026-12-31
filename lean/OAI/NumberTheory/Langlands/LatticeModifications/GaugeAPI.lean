module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Picks
import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Currency :: venues and active tax remittance

In Currency (comparison of probe bills when changing explicit coefficient size),
we need not have *all* the wires of the large world, nor match the selected
ones passively. Here is the local datum at selected wires: a `Mint`. Its gauges
may be active, supported outside the pocket used by the static
readings; kernels need only agree up to these gauges (`Mint.Swivels`).

We convert this to purely passive Lodge transport, with spins and pulses.
The key operation (`rotation`) is to move the *opposite* party's gauge
into one's pocket. It commutes with one's own gauge due to the support rule;
it acts uniformly on the seed itself by cast, not just on its views.
Disjoint-change compatibility of the kernels suffices: by Swivel
patching it persists with the first gauge stationary while the second
is moved into the pocket. Joint landings respect the induced spins.

A tool for P4, comparing ordinary and paid deals.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage

open scoped Ac

universe u

set_option backward.isDefEq.lazyProjDelta false

variable {S E : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    {F : AF S E} {A : Active F} {T : Store.{0}}
    {d : Stored T A} {r : T.Region} {C : TriCat.{0}} {I : Type u}
    (x : Stage d r C I) (p : Peels d r)

abbrev Insertion := ∀ B a : S, len S B = 1 → IsoA (x.w (B ⊗ₒ a)) (x.w a)

abbrev currencyInsertion : x.Insertion :=
  fun B a h => x.cast.iso (Pocket.peel (p B h).some a)

variable (k : x.Insertion)

def currencyHall : Hall S where
  cat := C
  coeff := E
  real := F
  w := x.w
  insert := k
  ix := I
  atom i := ⟨x.view i, x.wire i, x.bus i⟩

/-- The batch hall on the same peel. -/
@[implicit_reducible]
def currencyBatch : Stage d r C (Batch (x.currencyHall k)) where
  cast := x.cast
  view b := b.atom.view
  wire b := b.atom.wire
  read b := {
    app a := b.atom.run (Pocket.wire d r a)
    natural := by
      intro a c g
      cases b with
      | unit i => exact (x.read i).natural g
      | sum f =>
        refine bipro.ext_in fun i => ?_
        let t := fun i => (x.currencyHall k).atom (f i)
        change (A.wl _ g.val ≫ₐ (Atom.weigh t c).hom) ≫ₐ _ =
          ((Atom.weigh t a).hom ≫ₐ bipro.map _) ≫ₐ _
        erw [Mor.seq_assoc, Atom.weigh_proj, ← Mor.seq_assoc, A.wl_natural, Mor.seq_assoc,
          Mor.seq_assoc (Atom.weigh t a).hom, bipro.map_proj,
          ← Mor.seq_assoc (Atom.weigh t a).hom, Atom.weigh_proj,
          Mor.seq_assoc _ ((t i).run a).hom]
        exact congrArg (_ ≫ₐ ·) ((x.read (f i)).natural g)
  }
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

universe u w

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
  [Tensor R] [Abel R] [Measured R]
  {F : AF S E} {A : Active F} {T : Store.{0}}
  (d : Stored T A) (r : T.Region)

/-- Static presentation of a Hall. -/
structure Venue where
  cat : TriCat.{0}
  peel : Stage.Peels d r
  ix : Type u
  stage : Stage d r cat ix
  /-- Presentation of the insertion. By default the same as in `Stage.hall`.
  Letting this be explicit avoids relying on reduction of the peel
  (expensive, especially when comparing halls after pocket shrinking). -/
  cap : {k // k = stage.currencyInsertion peel} := ⟨_, rfl⟩

variable {d r}

abbrev Venue.hall (v : Venue d r) := v.stage.currencyHall v.cap.val

theorem Venue.hall_eq (v : Venue d r) : v.hall = v.stage.hall v.peel :=
  congrArg v.stage.currencyHall v.cap.property

theorem Venue.hall_insert (v : Venue d r) (B a : S) (h : len S B = 1) :
    v.hall.insert B a h = v.stage.cast.iso (Pocket.peel (v.peel B h).some a) :=
  congrArg (fun k => k B a h) v.cap.property

/-- Presents `v.hall.batch`. -/
@[implicit_reducible]
def Venue.batch (v : Venue.{u} d r) : Venue.{max u 1} d r where
  cat := v.cat
  peel := v.peel
  ix := Batch v.hall
  stage := v.stage.currencyBatch v.cap.val
  cap := v.cap

theorem Venue.batch_hall (v : Venue d r) : v.batch.hall = v.hall.batch := rfl

/-- Port conjugations agree on static wires for a joint landing. -/
def Venue.Joint (v z : Venue d r) {h : Landing S} (p : Port v.hall h)
    (q : Port z.hall h) : Prop :=
  ∀ {a b : S} (f : Mor (Pocket.passive d r a) (Pocket.passive d r b)),
    carry p (v.stage.cast.map f) = carry q (z.stage.cast.map f)

variable (t : Tax R S)

/-- Active gauge identification, wire by wire. -/
structure Mint (v : Venue.{u} d r) where
  ix : Type w
  idx : ix → v.ix
  wire : ix → R
  twist i : IsoA (F (t (wire i))) (F (v.hall.wire (idx i)))
  support i : d.Supports rᶜ (twist i).hom

variable {t} {s : T.Region} {v : Venue d r} {w : Venue d s}

namespace Mint

variable (x : Mint t v) (y : Mint t w)

@[implicit_reducible]
def stage : Stage d r v.cat x.ix where
  cast := v.stage.cast
  view i := v.stage.view (x.idx i)
  wire i := t (x.wire i)
  read i := AI.trans (G := Pocket.left d r (v.hall.wire (x.idx i))) {
    app a := A.wrIso (x.twist i) a
    natural {a b} f := by
      exact Eq.symm ((x.support i).commute f.2 disjoint_compl_left)
  } (v.stage.read (x.idx i))

abbrev lodge : Lodge t v.hall where
  ix := x.ix
  wire := x.wire
  idx := x.idx
  compare := x.stage.bus

theorem up_good (hv : v.hall.Good) : x.lodge.up.Good := by
  change (x.stage.currencyHall v.cap.val).Good
  have e : v.cap.val = x.stage.currencyInsertion v.peel := v.cap.property
  erw [e]
  exact (x.stage.adapted v.peel (show F.Scales 1 from hv.scale)
    (fun i => (hv.atom (x.idx i)).pos)).good

def pocket (br : T.Bank r) (j : y.ix) :
    IsoA (Pocket.passive d r (t (y.wire j))) (Pocket.passive d r (w.hall.wire (y.idx j))) :=
  Pocket.package (d.moveIso br.choose (y.twist j))
    ((d.supports_move ..).mono br.choose_spec)

/-- The induced spin, the opposite party's gauge from the seed perspective. -/
def rotation (v : Venue d r) (br : T.Bank r) : Spin v.hall y.lodge :=
  fun j => v.stage.cast.iso (y.pocket br j)

variable {M : Type}

/-- Kernel compatibility with Mint wires, including disjoint gauges. -/
structure Swivels (a : Deal x.lodge.down y.lodge.down M)
    (c : Deal v.hall w.hall M) : Prop where
  test i j ω : Swivel d (x.twist i) (y.twist j)
    (F.sub (t.liftCut (a.ker i j ω))) (F.sub (c.ker (x.idx i) (y.idx j) ω))
  mass i j ω : a.mass i j ω = c.mass (x.idx i) (y.idx j) ω

variable {x y} {a : Deal x.lodge.down y.lodge.down M} {c : Deal v.hall w.hall M}

private theorem braid_liftCut {B C : R} (U : Sb (B ⊗ₒ C)) :
    t.liftCut ((tBraid C B).hom.pull U) =
      (tBraid (t C) (t B)).hom.pull (t.liftCut U) := by
  rw [Tax.liftCut, t.scale.exact.sub_pull, ← Mor.seq_pull, t.braid, Mor.seq_pull]
  rfl

omit [Measured S] [Measured E] in
private theorem braid_sub {B C : S} (U : Sb (B ⊗ₒ C)) :
    F.sub ((tBraid C B).hom.pull U) = (F.map (tBraid B C).hom).push (F.sub U) := by
  rw [IsoA.pull_eq_push, tBraid_inv, F.sub_push_of_monic (IsoA.hom_monic _)]

theorem Swivels.swap (h : x.Swivels y a c) : y.Swivels x a.swap c.swap where
  mass j i ω := h.mass i j ω
  test j i ω := by
    simpa only [Deal.swap, braid_liftCut, braid_sub] using (h.test i j ω).swap

theorem Swivels.pulse (h : x.Swivels y a c) (br : T.Bank r) :
    Pulse x.lodge y.lodge c a (y.rotation v br) where
  mass := h.mass
  ker i j ω := by
    let g := (y.pocket br j).hom
    have move : (A.map (x.twist i).hom g.1).push (F.sub (t.liftCut (a.ker i j ω))) =
        F.sub (c.ker (x.idx i) (y.idx j) ω) := by
      simpa only [d.move_one] using! (h.test i j ω).push 1 br.choose
    let k := x.idx i
    change ((v.stage.cast.seq (v.stage.view k)).map g).push
      (((A.wr (x.twist i).hom _) ≫ₐ (v.stage.run k _).hom).push _) =
      (v.stage.run k _).hom.push _
    erw [← move, ← Mor.seq_push, Mor.seq_assoc, ← Mor.seq_push, Active.map, Mor.seq_assoc,
      ← (v.stage.read k).natural g]
    rfl

end Mint

theorem Venue.Joint.sync {z : Venue d r} {h : Landing S}
    {p : Port v.hall h} {q : Port z.hall h} (jnt : Venue.Joint v z p q)
    (y : Mint t w) (br : T.Bank r) :
    Sync p q y.lodge (y.rotation v br) (y.rotation z br) where
  spin j := jnt (y.pocket br j).hom
  insert B a h := by
    erw [v.hall_insert, z.hall_insert]
    exact jnt (Pocket.peel (v.peel B h).some a).hom

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
