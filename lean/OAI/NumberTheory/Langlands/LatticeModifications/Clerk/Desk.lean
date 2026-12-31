module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Yearbook

/-!
# Wheel speakers

At a desk, a word is supplied with a battery. Thus it speaks
on actual lamp windows in gauge 1. We'll transport the booklet
prices and inequalities through this speaker, at an arbitrary
share (even 0).

* Year cost: actual gap in the lamp, times lamp factor. Not a
  priori bounded over years.
* Era cost (`cost`): priced by the booklet.
* Bill: limit of Era costs (as opposed to share × this limit).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I} {p : Lamps M}

/-- Speaker client. -/
structure Client (M : Machine I) where
  A : I → Tokens
  E : Battery M

namespace Client

variable (x : Client M)

abbrev target : Battery M := fun i => M.V i (x.A i)
abbrev wire : Battery M := fun i => x.target i ⊗ₒ x.E i

abbrev obj (p : Lamps M) (i) := (p i).eval (x.wire i)

abbrev Cuts (p : Lamps M) := ∀ i, Sb (x.obj p i)

def sees (P : Plate p) : x.Cuts p :=
  fun i => P.wr i (x.A i) (x.E i)

end Client

/-- Wheel price desk. -/
structure Desk (U : UFrame I) (h : Holders p) (S : Type*) where
  ep : U.Epoch
  b : Books h.gears
  Z : Booklet h b S
  W : ℝ

namespace Desk

variable {U : UFrame I} {h : Holders p} {S : Type*} (d : Desk U h S)

/-- Year scalar at price height k. -/
def key (k : ℝ) (i : I) :=
  (h i).alpha ((h i).width * (k / d.W))

def plate (a : S → ℝ) : Plate p :=
  (d.Z.panel d.ep a).screen

variable (x : Client M)

def wordCut (a : S → ℝ) : x.Cuts p :=
  x.sees (d.plate a)

abbrev reg (t : I) := d.Z.reg d.ep x.A t

abbrev coin := d.Z.coin U x.A

abbrev cost := d.Z.cost d.ep x.A

def bill (a : S → ℝ) : ℝ := limUnder U.f (d.cost x a)

/-- Annual share. -/
def share (i : I) :=
  (M.bench i).rank (x.E i) * (d.coin x).unit i / (h i).width

/-- Speaker validity for observing Wheel prices. -/
structure Listens (m : ℝ) : Prop where
  valid : h.Valid U
  uses : d.Z.Uses d.ep d.W x.A
  budget : ∃ C, ∀ᶠ t in U.f, ∃ r ≤ C, (d.reg x t).Fiscal r
  income : Tendsto (d.share x) U.f (𝓝 m)

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
