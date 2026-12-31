module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Readout
public import OAI.NumberTheory.Langlands.LatticeModifications.GaugeAPI

/-!
# Posed grids (P4 pairing prescription)

For the package see `GraftAPI`. The insertion isos are administrative;
they don't enter prescribed measurements. We leave the grid specs
independent of these, and when making the actual station for
measurement, arrange (choice) that any existence proof of suitable
insertion isos will validate the station as is.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

universe u u'

variable {S E R : Ac.{0}} [Tensor S] [Abel S] [Measured S] [Abel E] [Measured E]
    [Tensor R] [Abel R] [Measured R]
    {F : AF S E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}

/-- An alternative gauge/type for a single wire, via an active comparison. -/
structure Slot (t : Tax R S) (v : Venue.{u} d r) where
  idx : v.ix
  wire : R
  twist : IsoA (F (t wire)) (F (v.hall.wire idx))

/-- A posed measurement grid with its wires; tests as for a booth. -/
structure Pose (t : Tax R S) (v : Venue.{u} d r) where
  shape : Format
  slot : shape.Label → Slot t v
  price : Price v.cat
  edge (p : shape.Test) (k : ℕ) :
    Mor (slot (shape.atTerm p k)).wire (slot (shape.atTerm p (k+1))).wire
  move (p : shape.Test) (k : ℕ) :
    AT (v.hall.view (slot (shape.atTerm p k)).idx)
       (v.hall.view (slot (shape.atTerm p (k+1))).idx)

namespace Pose

variable {t : Tax R S} {v : Venue.{u} d r} (x : Pose t v)

abbrev idx   (i : x.shape.Label) := (x.slot i).idx
abbrev wire  (i : x.shape.Label) := (x.slot i).wire
abbrev twist (i : x.shape.Label) := (x.slot i).twist

abbrev screen : Screen x.shape v.cat E where
  view i := v.hall.view (x.idx i)
  edge := x.move

def hover (i) : AI ((tLeft (t (x.wire i))).seq F) ((tLeft (v.hall.wire (x.idx i))).seq F)
  := ⟨A.wrIso (x.twist i), fun f => (A.wr_natural _ f).symm⟩

def compare (i) :
    AI ((tLeft (x.wire i)).seq (t.toAF.seq F))
      ((t.toAF.seq v.hall.w).seq (v.hall.view (x.idx i))) :=
  ((t.left (x.wire i)).symm.post F).trans
    (((x.hover i).trans (v.hall.atom (x.idx i)).compare).pre t.toAF)

variable (t v)

/-- Auxiliary choice in forming a station: insertion isos on batteries.
This won't affect quotes or readings. -/
abbrev Cap := ∀ B a : R, len R B = 1 → IsoA (v.hall.w (t (B ⊗ₒ a))) (v.hall.w (t a))

abbrev baseAt (i : Cap t v) : Base R := { t.base v.hall.toBase with insert := i }

variable {t v}

abbrev atCap (i : Cap t v) : Station (baseAt t v i) x.shape where
  price := x.price
  coeff := E
  screen := x.screen
  real := t.toAF.seq F
  wire := x.wire
  edge := x.edge
  compare := x.compare

def cap : Cap t v :=
  haveI : Nonempty (Cap t v) := ⟨(t.base v.hall.toBase).insert⟩
  Classical.epsilon fun i => (x.atCap i).Good

abbrev base := baseAt t v x.cap
abbrev station : Station x.base x.shape := x.atCap x.cap

lemma good_of_atCap {x : Pose t v} {i : Cap t v} (h : (x.atCap i).Good) :
    x.station.Good :=
  Classical.epsilon_spec (show ∃ i, (x.atCap i).Good from ⟨i, h⟩)

/-- Grid conditions (see Station.Good for also the ambient conditions). -/
structure Good : Prop where
  projects : x.screen.Projects x.price
  edge (a) (p : x.shape.Test) (k : ℕ) :
    ((x.compare _).app a).hom ≫ₐ (x.move p k).app (v.hall.w (t a)) =
    F.map (t.map (x.edge p k ▷ₐ a)) ≫ₐ ((x.compare _).app a).hom

abbrev Quoted (bank : Bank R) (χ : v.cat → ℝ) :=
  Currency.Quoted x.station bank χ

abbrev CQuoted (bank : Bank R) (χ : v.cat → ℂ) :=
  Currency.CQuoted x.station bank χ

variable {w : Venue.{u'} d r} {M : Type}
    (y : Pose t w) (k : Imprint x.wire y.wire M) (c : Deal v.hall w.hall M)

/-- Identification with a prescribed deal, gaugewise. -/
structure Paired : Prop where
  test (i j ω) : Swivel d (x.twist i) (y.twist j)
    (F.sub (t.liftCut (k.ker i j ω))) (F.sub (c.ker (x.idx i) (y.idx j) ω))
  mass (i j) : k.mass i j = c.mass (x.idx i) (y.idx j)

end Pose

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
