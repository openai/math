module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Stability
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core

/-!
# Full bands for averaging and preservation on retained intervals

*Arithmetic estimates* §E8. based also on the averaging API choices
(`AverageRule`) in the LimitStates directory.

A `CalibrationTest` is an averaging recipe on the pad and on any ribbon.
`Works` records the full band and interval properties;
`ChordLaw`, `DiskLaw`, `BaryLaw` assert them in the three cases.
`Works` is formulated on raw (representative) families so as
to apply to arbitrary given continuous boundary data.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

open LimitStates Filter Set OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped Alphabet

universe v
variable [Digit] {α : Type}

structure CalibrationTest (B : Batch α) (t : Therm) (I : Type) [Finite I] (S : α → Type v) where
  smooth {i} : (S i → StateSpace (B.arena i) t I) → Prop
  ring {i} : (S i → StateSpace (B.arena i) t I) → StateSpace (B.arena i) t I
  regular {i} {J : DigitBand I} : (S i → B.arena i (Labels J)) → Prop
  hear {i} {J : DigitBand I} : (S i → B.arena i (Labels J)) → B.arena i (Labels J)

namespace CalibrationTest

abbrev Family (B : Batch α) (t : Therm) (I : Type) [Finite I] (S : α → Type v) :=
  ∀ i, S i → StateSpace (B.arena i) t I

variable {B : Batch α} {t : Therm} {I : Type} [Finite I] {S : α → Type v}
variable (c : CalibrationTest B t I S)

def sample (x : Family B t I S) (s : ∀ i, S i) : BandFamily B t I :=
  fun i => x i (s i)

def center (x : Family B t I S) : BandFamily B t I :=
  fun i => c.ring (x i)

def listen {i} (x : S i → StateSpace (B.arena i) t I) (J : DigitBand I) :=
  c.hear (fun s => (x s).restrict J)

def listenOn (x : Family B t I S) (J : α → DigitBand I) :
    Raw B (fun i => Labels (J i)) :=
  fun i => c.listen (x i) (J i)

def listenFull (x : Family B t I S) (u) : Raw (B.deepIn u) (FullLabels I) :=
  fun p => c.listen (x p.1) (radial p.2)

structure Nice {i} (x : S i → StateSpace (B.arena i) t I) : Prop where
  smooth : c.smooth x
  close : ∃ b : Bond, ∃ R : ℝ, ∀ s, (x s).Close b R

structure Good (x : Family B t I S) : Prop where
  nice : ∀ᶠ i in B.U, c.Nice (x i)
  live : ∀ s, (sample x s).Live

/-- Fixed-index rules. In particular `estimate` means that
uniform approximants approximate the average with the same accuracy. -/
structure At (i : α) : Prop where
  regular_restriction {x : S i → StateSpace (B.arena i) t I} (h : c.smooth x) (J) :
    c.regular (fun s => (x s).restrict J)
  caps {J : DigitBand I} {y : S i → B.arena i (Labels J)} (h : c.regular y)
    (hc : ∀ s, Arena.Caps t.l t.u (y s)) :
    Arena.Caps t.l t.u (c.hear y)
  close {x : S i → StateSpace (B.arena i) t I} (h : c.smooth x)
    {b R} (hc : ∀ s, (x s).Close b R) :
    (c.ring x).Close b R
  estimate {x : S i → StateSpace (B.arena i) t I} (hx : c.smooth x)
    {J : DigitBand I} {y : S i → B.arena i (Labels J)} (hy : c.regular y)
    {d : ℝ} (hd : ∀ s, dist (x s).val (AmbientSpace.embed t (y s)) ≤ d) :
    dist (c.ring x).val (AmbientSpace.embed t (c.hear y)) ≤ d

variable [Arena.Facts]

/-- The full-band and interval rules. -/
structure Works : Prop where
  at_i (i) : c.At i
  proxy {i} {x : S i → StateSpace (B.arena i) t I} (h : c.Nice x) :
    (c.ring x).Proxy (fun n => c.listen x (radial n))
  live {x} (h : c.Good x) : (c.center x).Live
  mono {x y} (hx : c.Good x) (hy : c.Good y) (h : ∀ s, (sample x s).obj ≤ (sample y s).obj) :
    (c.center x).obj ≤ (c.center y).obj
  interval {x} (hx : c.Good x) {a b}
    (h : ∀ s, (sample x s).obj ∈ Icc a b) : (c.center x).obj ∈ Icc a b
  listenFull {x} (hx : c.Good x) (u) :
    (c.listenFull x u).Shows ((c.center x).obj.fullIn u)
  listenOn {x} (hx : c.Good x) {a b}
    (h : ∀ s, (sample x s).obj ∈ Icc a b)
    {J} (retain : a.Retains b J) :
    (c.listenOn x J).Shows ((c.center x).obj.restrict J)

theorem Works.unique {c : CalibrationTest B t I S} (hc : c.Works) {x y}
    (hx : c.Good x) (hy : c.Good y)
    (h : ∀ s, (sample x s).obj = (sample y s).obj) :
    (c.center x).obj = (c.center y).obj :=
  le_antisymm (hc.mono hx hy (fun s => (h s).le)) (hc.mono hy hx (fun s => (h s).ge))

end CalibrationTest

namespace CalibrationTest

open SurfaceEnergy MeasureTheory

variable (B : Batch α) (t : Therm) (I : Type) [Finite I]

def geo (r : α → unitInterval) : CalibrationTest B t I (fun _ => Bool) where
  smooth _ := True
  regular _ := True
  ring {i} f := chord (f false) (f true) (r i)
  hear {i} _ f := chord (f false) (f true) (r i)

open Classical in
def disk : CalibrationTest B t I (fun _ => Circle) where
  smooth := Continuous
  regular := Continuous
  ring f := if h : Continuous f then wCenter ⟨f,h⟩ else f 1
  hear f := if h : Continuous f then wCenter ⟨f,h⟩ else f 1

theorem disk_ring {i} (f : C(Circle, StateSpace (B.arena i) t I)) :
    (disk B t I).ring f = wCenter f := dite_eq_left f.continuous

theorem disk_hear {i} {J : DigitBand I} (f : C(Circle, B.arena i (Labels J))) :
    (disk B t I).hear f = wCenter f := dite_eq_left f.continuous

def moment {S : α → Type v} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (p i)] : CalibrationTest B t I S where
  smooth := IsL1 (p _)
  regular := IsL1 (p _)
  ring := bary (p _)
  hear := bary (p _)

end CalibrationTest

-- End section parameters for the laws.
end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

open LimitStates MeasureTheory CalibrationTest

universe v

class ChordLaw : Prop extends Arena.Facts where
  chordWorks [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I]
      (r : α → unitInterval) : (geo B t I r).Works

class DiskLaw : Prop extends Arena.Facts where
  diskWorks [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I] :
    (disk B t I).Works

class BaryLaw : Prop extends Arena.Facts where
  momentWorks [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm) (I : Type) [Finite I]
    {S : α → Type v} [∀ i, MeasurableSpace (S i)] (p : ∀ i, Measure (S i))
    [∀ i, IsProbabilityMeasure (p i)] : (moment B t I p).Works

export ChordLaw (chordWorks)
export DiskLaw (diskWorks)
export BaryLaw (momentWorks)

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.CalibrationTest

open LimitStates Filter OAI.NumberTheory.Transcendence.Schanuel.CAT

variable [Digit] {α : Type} {B : Batch α} {t : Therm} {I : Type} [Finite I]
variable {x y : BandFamily B t I}

def link (x y : BandFamily B t I) : Family B t I (fun _ => Bool) :=
  fun i => pick (x i) (y i)

section

variable [Core] [B.VanishingBatch]

lemma sample_link {a b} (hx : x.Shows a) (hy : y.Shows b) (s : α → Bool) :
    (sample (link x y) s).Shows a ∨ (sample (link x y) s).Shows b := by
  by_cases h : ∀ᶠ i in B.U, s i = true
  · right
    exact hy.of_eventuallyEq (h.mono fun _ hi => (ite_eq_left hi).symm)
  · left
    exact hx.of_eventuallyEq ((Ultrafilter.eventually_not.mpr h).mono fun _ hi => (ite_eq_right hi).symm)

lemma good_link (r) (hx : x.Live) (hy : y.Live) : (geo B t I r).Good (link x y) where
  nice := by
    filter_upwards [hx.localized, hy.localized] with i hi hj
    obtain ⟨b,hi,hj⟩ := (hi.eventually.and hj.eventually).exists
    exact ⟨trivial, b, 1, Bool.forall_bool.mpr ⟨hi,hj⟩⟩
  live s := (sample_link hx.shows hy.shows s).elim (·.live) (·.live)

end

abbrev Loops (B : Batch α) (t : Therm) (I : Type) [Finite I] :=
  ∀ i, C(Circle, StateSpace (B.arena i) t I)

lemma disk_center (u : Loops B t I) :
    (disk B t I).center (fun i => u i) = fun i => wCenter (u i) :=
  funext fun _ => disk_ring ..

variable [StateSpace.CoreLaw] [B.VanishingBatch]

def onRibbon {i} (u : C(Circle, StateSpace (B.arena i) t I)) (J : DigitBand I) :
    C(Circle, B.arena i (Labels J)) where
  toFun z := (u z).restrict J
  continuous_toFun := (StateSpace.lipschitz_restrict _).continuous.comp u.continuous

lemma disk_listen {i} (u : C(Circle, StateSpace (B.arena i) t I)) (J : DigitBand I) :
    (disk B t I).listen u J = wCenter (onRibbon u J) :=
  disk_hear _ _ _ (onRibbon u J)

lemma disk_listenOn (u : Loops B t I) (J : α → DigitBand I) :
    (disk B t I).listenOn (fun i => u i) J = fun i => wCenter (onRibbon (u i) (J i)) :=
  funext fun _ => disk_listen ..

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.CalibrationTest
