module

public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Desk
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Squeeze
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fog
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Issue

/-!
# Required swap law for speakers

The law asks that two speakers at the same width have
isomorphic unit-gauge words, preserving all self-squeezing
plates. Widths must be equal year by year or approaching the
same exact width; markers are the same and battery fees
converge to the same amount.

Also asks that for every (exact-width, badged) swarm there
be some such speaker, matching every receipt.
-/


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter PIT Supply Custodian
open scoped Topology Ac

variable {I : Type} {M : Machine I}

variable (r : PIT.Station I)

/-- A client at given mass. -/
structure Speaking (x : Qty) (a : Client M) (m : I → Marker) (c : ℝ) : Prop where
  ord : OrdMark r x a.A m
  mass : Tendsto (fun i => (M.bench i).rank (a.E i) * r.unit m i) r.U.f (𝓝 c)

/-- At exact nominal width. -/
def Precise (x : Qty) (a : Client M) : Prop :=
  Approaches r.U r.F (fun i => (a.A i).width) x

/-- Audience: marked swarm at exact nominal width. -/
def Audience (x : Qty) (b : Batch M.N) : Prop :=
  Swarm {r with pad := 0} x b ∧ ∃ n, PIT.Badge r b n

/-- Physical mass of the audience. Independent of badge. -/
def AudienceMass (b : Batch M.N) (c : ℝ) : Prop :=
  ∀ m, PIT.Badge r b m →
    Tendsto (fun i => weight M b i * r.unit m i) r.U.f (𝓝 c)

variable (p : Lamps M) [Serre.Available.{0}]

/-- Unit fog at the desk (`PIT.air` expanded). -/
abbrev room : Fog I := { U := r.U, p i := (p i).film }

abbrev voice (a : Client M) := (room r p).fuse.obj (a.obj p)
abbrev house (b : Batch M.N) := (room r p).fuse.obj (glow p b)

variable {p}

abbrev heard (a : Client M) (P : Plate p) : Sb (voice r p a) :=
  (room r p).fuse.cut (a.sees P)

abbrev entry {b : Batch M.N} (R : Receipts M b) (P : Plate p) : Sb (house r p b) :=
  (room r p).fuse.cut (P.claim R)

def Matches (x : Qty) {a : Client M} {b : Batch M.N}
    (f : Mor (voice r p a) (house r p b)) : Prop :=
  f.IsIso ∧ ∀ P, Squeeze r x x P P → ∀ R, Receipts.Valid r.U R →
    f.push (heard r a P) = entry r R P

variable (p)

/-- Swap criterion. -/
structure Swap : Prop where
  words {x m c} {a b : Client M} :
    Speaking r x a m c → Speaking r x b m c →
    ((Precise r x a ∧ Precise r x b) ∨
      (∀ᶠ i in r.U.f, (a.A i).width = (b.A i).width)) →
    ∃ f : Mor (voice r p a) (voice r p b), f.IsIso ∧
      ∀ P, Squeeze r x x P P → f.push (heard r a P) = heard r b P
  invite {x} {b : Batch M.N} : Audience r x b →
    ∃ a m c, Speaking r x a m c ∧ AudienceMass r b c ∧ Precise r x a ∧
      ∃ f : Mor (voice r p a) (house r p b), Matches r x f

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
