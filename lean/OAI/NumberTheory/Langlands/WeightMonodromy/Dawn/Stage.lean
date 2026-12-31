module

public import OAI.NumberTheory.Langlands.AR.Room.Prism
public import OAI.NumberTheory.Langlands.AR.Ladder
public import OAI.NumberTheory.Langlands.AR.Quotients
public import OAI.NumberTheory.Langlands.Search.Compartment
public import OAI.NumberTheory.Langlands.Compress.Local.LocalCompress

/-!
# Rows and towers in search compression

Fixed entropy row with Rooms. A Stage is a candidate Gaussian lift,
with a fresh passive tower after lifting. A Cartridge is the resulting
compression signal into another row on another tower; this is the
basis of packetization.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn

variable {V : Type} {n : V → ℝ} {R : AR n} {s : R.Stationary}
  (B : R.Rooms s) (x : R.C) (Ω : Type)

/-- Tower, rooms and target row. -/
structure Deck (n : V → ℝ) (Ω : Type) where
  ladder : AR.Ladder n Ω
  rooms : (ladder.R 0).Rooms (ladder.clock 0)
  X : (ladder.R 0).C

namespace Deck
variable {Ω} (D : Deck n Ω)

abbrev ar := D.ladder.R 0
abbrev clock : D.ar.Stationary := D.ladder.clock 0
abbrev L := Sb (D.ar.gen D.X)
abbrev degree := D.ar.degree D.X
abbrev hall (v : V) := D.rooms v D.X

end Deck

/-- Lift to a row. -/
structure Stage extends Deck n Ω where
  H : Score (Sb (R.gen x)) → Score toDeck.L
  T (v : V) : B v x → toDeck.hall v

/-- Signal to a row. -/
structure Cartridge extends Deck n Ω where
  comp : Compress (R.degree x) toDeck.degree
  resonance (v : V) : comp.Local (B v x).prism (toDeck.hall v).prism

variable {B x Ω}

structure Stage.Valid (D : Stage B x Ω) (Λ : ℝ) (l : Panel.Law Ω) : Prop where
  tower : D.ladder.Good l
  basic : Search.BasicCompartment Λ (R.degree x) D.degree D.H
  loc (v : V) : Search.LocalCompartment Λ (R.degree x) D.degree D.H (n v)
    (B v x).prism (D.hall v).prism (D.T v)

structure Cartridge.Valid (D : Cartridge B x Ω) (l : Panel.Law Ω) : Prop where
  tower : D.ladder.Good l
  quotients : D.ar.HasQuotients

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
