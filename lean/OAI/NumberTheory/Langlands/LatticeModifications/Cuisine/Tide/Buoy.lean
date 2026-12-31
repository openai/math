module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Lift
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Focus

/-!
# Buoys: checking travel on plain stickers

Part of Tide layer.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

open Stereo

/-- An Era positive sticker, with year auxiliary from the wire core.
Such anchors will suffice to recognize the mixed cuts on all Swells. -/
structure Buoy (I : Type) (K : Ac.{0}) extends Sticker I where
  aux : I → K

variable {I J Z : Type} {K : Ac.{0}}

namespace Buoy

variable (t : Buoy I K)

def grain : Grain (fun _ : I => K) := ⟨t.bag, t.fare, t.aux⟩

def reindex (g : J → I) : Buoy J K :=
  ⟨t.toSticker.reindex g, fun j => t.aux (g j)⟩

variable [Tensor K]

def batch (x : Lot K I) : Batch x.M.N := (x.grain t.grain).box

variable [Serre.Available.{0}]

structure Valid (x : Lot K I) (t : Buoy I K) : Prop where
  focal : t.toSticker.Focal x.hedge.st
  holds : Holds x (t.batch x)

end Buoy

variable [Tensor K] [Serre.Available.{0}]

structure Inlay (x : Lot K I) (Z : Type) where
  k (t : Buoy I K) (z : Z) : Sb (G x (t.batch x))

open Projector
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b}

def Buoy.strip (t : Buoy I K) (u : P.Band) :
    Strip u (t.batch x) ((t.reindex b.base).batch y) :=
  u.seed t.grain

/-- Agreement on anchors at positive widths across a calendar lens.
The second mark will be valid in applications (given year compatibility). -/
def Sails (h : P.Plugged) (wide : Qty → Prop) (ink : Inlay x Z) (ink' : Inlay y Z) : Prop :=
  ∀ (u : P.Band) (t : Buoy I K) (w : t.Valid x), wide t.fare →
    (t.reindex b.base).Valid y →
    ∀ z, Paints h.flash.left (Flash.right b y.H) (((t.strip u).place h).total w.holds)
      (ink.k t z) (ink'.k (t.reindex b.base) z)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
