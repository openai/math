module

public import OAI.NumberTheory.Langlands.LatticeModifications.Garland
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Band

/-!
# Pie palette with pairing

In addition to unary sockets, we can pair two selected sockets,
one either side for each panel (with appropriate striker variants).
On each lane this relabels with a new mark the active band within
the read interval for that panel.

The notation for Tiara uses `y` for the would-be *wage* amounts without
pairing. A plan `g` says how much is to be paired, in *active mass*
units rather than socket units. For each lane it transfers this much
weight to the new mark, from the mark for that read interval. (This is
our external definition of `hope`, good for choosing rational exposures.)
For feasibility of the amount we ask `y` strictly large enough; dividing
`g` by band mass and taking out this wage on both sockets leaves the wage
`plain` to be used unpaired.

This only concerns the wages. For actual stock use one must also
account for helpers and any other work, e.g. extra normal pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Pie

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

structure Tiara (_a : S.QuakeShape) (ι : Type) where
  color : ι → S.clock.Color
  dock : Bool → ι

namespace QuakeShape
variable (a : S.QuakeShape)

abbrev Buckle := (k : Option S.clock.Aux) × Fin (a.pairs false k)

def buckles : a.Buckle ≃ S.clock.Panel where
  toFun b := a.panel false b.1 b.2
  invFun
    | .inl i => ⟨none, (a.arr false).legEquiv.symm i⟩
    | .inr j => ⟨some j, (0 : Fin 1)⟩
  left_inv := by
    rintro ⟨_|j, i⟩
    · simp [panel]
    · exact congrArg (Sigma.mk (some j)) (Subsingleton.elim (α := Fin 1) ..)
  right_inv := by rintro (i|j) <;> simp [panel]

end QuakeShape

namespace Marks

variable {a : S.QuakeShape}

abbrev first (a : S.QuakeShape) : (twin a).Side :=
  ⟨false, Finset.mem_singleton_self _⟩

/-- Same side for left-ordinary marks. -/
abbrev prev (a : S.QuakeShape) : (left a).Side := first a

/-- Remembers ordinary marks. -/
def embed (a : S.QuakeShape) (x : (left a).Atom) : (twin a).Atom :=
  ⟨x.1, x.2.elim Sum.inl (fun y => by cases y with | mk z _ => cases z.2)⟩

/-- Mark of the read interval. -/
abbrev home (b : a.Buckle) :=
  (twin a).usual (first a) b.1 (.inl (b.2,true))

/-- Mark only used on the active band. -/
abbrev away (b : a.Buckle) (lane : Bool) :=
  (twin a).special rfl b.1 b.2 lane

end Marks

namespace Tiara

open Marks

variable {a : S.QuakeShape} {ι : Type} (T : Tiara a ι)

abbrev marks (_T : Tiara a ι) := twin a

def hub := T.color (T.dock false)

def base : Garland a {false} ι where
  side _ := prev a
  color := T.color

abbrev Socket := T.base.Socket

structure Good (p : Nat.Primes) : Prop extends T.base.Good p where
  same (lane) : T.color (T.dock lane) = T.hub

def socket (b : a.Buckle) (lane : Bool) : T.Socket :=
  (T.dock lane, b.1, some (.inr (a.buckles b,lane)))

lemma socket_inj {b c L R} (h : T.socket b L = T.socket c R) : b = c ∧ L = R := by
  have e : some (Sum.inr (a.buckles b,L)) = some (Sum.inr (a.buckles c,R)) :=
    congrArg (fun k => k.2.2) h
  simpa using e

def split (b : a.Buckle) := a.bandSplit false b.1 b.2 T.hub

abbrev mass (b : a.Buckle) := (T.split b).band.mass

def pair (g : a.Buckle → ℝ) (b : a.Buckle) := g b / T.mass b

set_option backward.isDefEq.respectTransparency.types false in
/-- Use on sockets for pairing, per each lane. -/
def spent (g : a.Buckle → ℝ) : T.Socket → ℝ :=
  ∑ b, T.pair g b • ∑ lane, point (T.socket b lane)

def plain (y : T.Socket → ℝ) (g : a.Buckle → ℝ) : T.Socket → ℝ :=
  y - T.spent g

structure Possible (y : T.Socket → ℝ) (g : a.Buckle → ℝ) : Prop where
  wage_pos (k) : 0 < y k
  g_pos (b) : 0 < g b
  room (b) (lane) : g b < y (T.socket b lane) * T.mass b

end Tiara

namespace Marks

variable {a : S.QuakeShape}

set_option backward.isDefEq.respectTransparency.types false in
/-- Result of transferring `g` out of the unary exposures `x`. -/
def transfer (x : (left a).Atom → ℝ) (g : a.Buckle → ℝ) : (twin a).Atom → ℝ :=
  tally (fun m => point (embed a m)) x +
    ∑ b, g b • ∑ lane, (point (away b lane) - point (home b))

set_option backward.isDefEq.respectTransparency.types false in
lemma tally_transfer {V : Type*} [AddCommGroup V] [Module ℝ V]
    (z : (twin a).Atom → V) (x g) :
    tally z (transfer x g) = tally (fun m => z (embed a m)) x +
      ∑ b, g b • ∑ lane, (z (away b lane) - z (home b)) := by
  unfold transfer
  rw [map_add, tally_apply (x := x), tally_apply (x := x)]
  simp only [map_sum, map_smul, map_sub, tally_point]

end Marks

namespace Tiara

open Marks

variable {a : S.QuakeShape} {ι : Type} [Fintype ι] (T : Tiara a ι) (p : Nat.Primes)

def hope (y : T.Socket → ℝ) (g : a.Buckle → ℝ) : T.marks.Atom → ℝ :=
  transfer (T.base.hope p y) g

end Tiara
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
