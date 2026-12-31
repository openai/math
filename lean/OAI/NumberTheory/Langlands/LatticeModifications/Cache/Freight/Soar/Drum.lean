module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.Soar

/-! Concurrent dials through a joint scope. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Tube Antennas
open _root_.CategoryTheory
open Wharf

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
  {I J M : Type} {F G : Face} {d : Bool}
variable {x : Ceiling K I M F G} {y : Ceiling K J M F G}

namespace Soar

variable {c : Soar x y d}
variable {σ : Type} [Fintype σ] {D : σ → ℕ} {a : Lab.Stencil σ F}
variable {E : Unit → ℕ} {b : Lab.Stencil Unit G}
variable {j : LensDial c.staticP D a} {l : LensDial c.dynP E b}

structure Drum (j : LensDial c.staticP D a) (l : LensDial c.dynP E b) where
  band : c.P.Band
  z : Antennas.Ribbon band j.left.batch j.right.batch j.src.reel j.tgt.reel
  web : Antennas.Ribbon band l.left.batch l.right.batch l.src.reel l.tgt.reel
  west : Rising c.r.toRig j.left l.left
  east : Rising c.r'.toRig j.right l.right

variable (j l) in
theorem markL : x.w.At j.left l.left :=
  ⟨j.mark₁.mark,l.mark₁.mark,j.mark₁.scaled,l.mark₁.scaled⟩

variable (j l) in
theorem markR : y.w.At j.right l.right :=
  ⟨j.mark₂.mark,l.mark₂.mark,j.mark₂.scaled,l.mark₂.scaled⟩

theorem drum [GeneralizedBooleanAlgebra M] [TowKit] (p : x.w.Sound) (q : y.w.Sound) :
    Nonempty (Drum j l) := by
  have := narrow_nonempty c.plug.whole
  obtain ⟨u,⟨z⟩,⟨v⟩⟩ := ((Faces.ribbon (P := c.P) j.faces c.plug.whole).and
    (Faces.ribbon (P := c.P) l.faces c.plug.whole)).exists
  obtain ⟨k⟩ := rise p c.r.toRig (markL j l)

  obtain ⟨k'⟩ := rise q c.r'.toRig (markR j l)
  exact ⟨u,z,v,k,k'⟩

namespace Drum
variable (w : Drum j l)

abbrev transmit :
    l.Match ⟨w.band.atRow,w.band.good,w.band.large⟩ :=
  ⟨⟨w.web.stamp.pkt,w.web.stamp.left,w.web.stamp.right⟩,w.web.pair,w.web.left,w.web.right⟩

abbrev kite : Whistle c.r.yrs x.U G x.m l.left := w.west.kite
abbrev kite' : Whistle c.r'.yrs y.U G y.m l.right := w.east.kite

theorem kite_ok : w.kite.ok := by
  unfold Whistle.ok
  rw [c.r.outer]
  exact w.west.sky

theorem kite'_ok : w.kite'.ok := by
  unfold Whistle.ok
  rw [c.r'.outer]
  exact w.east.sky
