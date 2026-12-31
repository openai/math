module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.BranchJoint
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Scene
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Payout

/-!
# Settlement ABI for peak price estimates

Between peak testing and Rees specialization for an actual aperture. One
input transcript determines `inp`, one upper representation sequence. The
statement `Settles` is the payout to prove for that input. It already
includes all positive apertures, both active slots and all passive static
widths along the line direction.

`Award.Ready` intentionally includes sharp assumptions on the constants.
In the application make sure to pick keys *coherently* for different
pairs when requesting this assertion (the ABI around `Settles` alone
doesn't specify uniformity).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak
open _root_.CategoryTheory DG PIT Supply Lab Wall


variable {r : Roster} {I : Type} {S : Shape r} {B : Machine I}

abbrev Pod.test (x : Pod S B) := x.edict.program.test
abbrev Pod.Branch (x : Pod S B) := Peak.Branch x.test (orthant x.F)

abbrev Arena.test (v : Arena S B) (a : v.Bids) := (v.edict a).program.test
abbrev Arena.target (v : Arena S B) (p : Pod S B) := v.m.target p.H

variable {x y : Pod S B} {v : Arena S B}

namespace Duo

structure Links (p : Duo x y v) (a : v.Bids) : Prop where
  left : v.Linked p.left a
  right : v.Linked p.right a

variable {p : Duo x y v} {a : v.Bids} (h : p.Links a)

/-- `sat` is width scalar of the Y satellite. -/
structure Askable (sat : ℚ) : Prop where
  left : CanAsk h.left (v.target y sat)
  right : CanAsk h.right (v.target x sat)

end Duo

/-- One measurement pair and its normalization.
`η` is the measurement discrepancy budget, already converted into price units.
`amount` is the aperture normalization constant, *before* including powers
of the aperture; thus proportional to the volume of the mask by design.
-/
structure Award (x y : Pod S B) where
  left : x.Branch
  right : y.Branch
  K : Key
  η : ℝ
  amount : ℝ

structure Award.Ready (q : Award x y) (p : Duo x y v) : Prop where
  left : q.left.Plumb x.H
  right : q.right.Plumb y.H
  ok : q.K.OK
  overhead : q.K.C = 2 * p.C
  nonneg : 0 ≤ q.η
  pos : 0 < q.amount

variable {p : Duo x y v} {a : v.Bids}

/-- Peak settlement for one transcript, all static payouts.
`seq` is to be fed the raw lifting of a presenting sequence for a source;
`inp` is to be fed that source's pure-width fare.
-/
def Settles (h : p.Links a) (q : Award x y) (sat : ℚ)
    (M : Metal) (inp : ℂ → Fare)
    (seq : Diag DG.seq ((v.test a).Rep M.C)) : Prop :=
  ∃ s : Score, s.OK q.K inp q.η ∧
    AllRates h.left (v.target y sat) q.left x.H .X M q.K q.amount inp s seq ∧
    AllRates h.right (v.target x sat) q.right y.H .Y M q.K q.amount inp s seq

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
