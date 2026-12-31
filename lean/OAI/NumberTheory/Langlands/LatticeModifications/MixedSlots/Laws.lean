module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Stamp
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Piece.Ink
public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Column.Forecast
public import OAI.NumberTheory.Langlands.LatticeModifications.CrownSeat
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hdr
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLedger

/-!
# Rank & energy claim for an assay on a mixed word

Model prices use actual poses. Part of the claim is calibration at the limiting tags
and frame independence of the measured height also at the actual tags, eventually.
Polarization at the base model via both sides on a header.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open AG Wall

namespace Stamp

variable (d : Stamp w)

abbrev Header := d.rattle.Hdr d.A
abbrev Rig := d.A.Rig

variable (H : d.Header) (X : d.Rig)

/-- Initial horizontal class + rear horizontal class. -/
def polar (hx : H.On X.cell) : EPicR X.farm.special.gd :=
  X.farm.hrz w.left + H.right X.cell hx w.right

/-- The joint model and its accounting data. -/
abbrev column (hx : H.On X.cell) (b : d.A.bunker.Ledger) : Column X :=
  ⟨b.crop X, w.sigma, d.polar H X hx⟩

def measure {z} (x : w.Sites z) (f : (w.scene w.base z).Framed) :=
  X.M.measure X.r d.t f.pilot (w.stone x)

def height (h : VDivR X.farm.param) {z} (x : w.Sites z) : ℝ :=
  d.measure X x ((w.scene w.base z).costume (w.strings w.base x)) h

abbrev costs (a : Trial w) (h : VDivR X.farm.param) : Price a.Pose :=
  fun x => d.height X h (a.sites x.2)

/-- Eligibility to assert the pressure laws at the models of a header. -/
def CanPrint (Q : Kollege) (n : ℕ) :=
  n ≤ d.floor ∧ d.Fits w.tags ∧ Q.accept _ _ H

variable {Ω : Type} [MeasurableSpace Ω]

/-- Model calibration and formulas, including `Forecast` (rank and energy). -/
structure Printed (hx : H.On X.cell) (b : d.A.bunker.Ledger)
    (a : Trial w) (x : Assay a.Pose Ω) : Prop where
  calibrated : X.M.Calibrated X.r d.t (w.scene w.base w.tags)
  repr (h) : ∀ᶠ i in a.U.f, ∀ y : w.Sites (a.tags i),
    ∀ f : (w.scene w.base (a.tags i)).Framed, f.strings = w.strings w.base y →
      d.height X h y = d.measure X y f h
  bounded (h) : ∃ K, ∀ z, ∀ y : w.Sites z, |d.height X h y| ≤ K
  honest : (d.column H X hx b).C.Honest
  degree : w.volume = ∑ i, (d.column H X hx b).mass 0 i
  forecast (r) : (d.column H X hx b).Forecast x a.U.f r (d.costs X a)

end Stamp

variable (w)

/-- Model availability. -/
structure Covers (Q : Kollege) (n : ℕ) : Prop where
  stamp (k) : ∃ d : Stamp w, d.floor = k ∧ d.Fits w.tags
  header (d : Stamp w) : n ≤ d.floor → d.Fits w.tags →
    ∃ H : d.Header, Q.accept _ _ H
  rig (d : Stamp w) (H : d.Header) : d.CanPrint H Q n →
    ∀ k : ℕ, ∃ X : d.Rig, H.On X.cell ∧ (k : ℕ∞) ≤ X.O.level

variable {Ω : Type} [MeasurableSpace Ω]

/-- Rank & energy laws with threshold n. -/
structure Laws (Q : Kollege) (n : ℕ)
    (book : ∀ d : Stamp w, d.A.bunker.Ledger)
    (a : Trial w) (x : Assay a.Pose Ω) : Prop where
  sound : x.Sound a.U.f
  absolute (r) : x.Upper a.U.f r w.volume
  printed (d : Stamp w) (H : d.Header) : d.CanPrint H Q n →
    ∀ X : d.Rig, ∀ hx, d.Printed H X hx (book d) a x

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
