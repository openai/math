module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tablet
public import OAI.NumberTheory.Langlands.LatticeModifications.Moon
public import OAI.NumberTheory.Langlands.LatticeModifications.Subscribe

/-!
# Geometry at a wall cue

A cue gives a precision profile for one or more acts.
The same cue can thus be used on either bank separately.

Public vocabulary and basic reductions for
the specialization of the geometric comparison settings
in the presence of venue data (quakes and their palettes).
Like the Turns and Exchanges of `Subscribe`, but
allowing mixed precision, caller's choice of crown
and returning the settings themselves, including
call-gates applicable to arithmetic comparisons.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall

namespace Opera

open FieldSetup Scope.Quake
open Supply

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p}

open Polynomial

structure Pin (l : S.Scope p) where
  q : l.ground.k[X]
  vanish : q.eval 0 = 0
  N : WithTop ℕ+

/-- Parameter, tag polynomials, precisions, clearance floor. -/
structure Cue (l : S.Scope p) where
  sunset : Sunset l
  pin : S.clock.Panel → Pin l

namespace Cue

variable (u : Cue l)

abbrev t := u.sunset.t
abbrev floor := u.sunset.floor

abbrev stamp : Signet l Unit where
  t := u.t
  nonzero := u.sunset.nonzero
  small := u.sunset.small
  q _ i := (u.pin i).q
  vanish _ i := (u.pin i).vanish
  N _ i := (u.pin i).N

/-- Uniform on all unary acts and precisions. -/
abbrev High (c : Census) := l.moon c.min ≤ u.floor

abbrev diadem (q : l.Quake) (h) : Diadem (q.rise h) :=
  ⟨u.stamp, u.floor⟩

abbrev A (q : l.Quake) (h) : Ordnance (q.form h) := (u.diadem q h).A

abbrev Fits (q : l.Quake) := u.stamp.Fits (fun _ => q.tag)

theorem Fits.bank {u : Cue l} {q} (e : u.Fits q) (d) : u.Fits (q.bank d) := e

abbrev Opens (q : l.Quake) (h) := (u.diadem q h).Opens

lemma opens (q : l.Quake) (h) (o : q.shape.Ordinary) : u.Opens q h :=
  Signet.opens_of_ordinary _ fun _ => o

abbrev call (q : l.Quake) (h) (x : q.Pair) : (u.A q h).Call :=
  (u.diadem q h).call (fun _ => q.tag) (fun _ => x)

abbrev table {q : l.Quake} {h} (k : Crown (u.diadem q h)) : q.Table h (u.A q h) :=
  k.table (fun _ => q.tag)

variable {q : l.Quake} {h : q.SoundWave}

/-- Exchange cue condition at this pivot (additional to `Fits`).
Only two exact tags needed. -/
structure Splits (q : l.Quake) (b : q.shape.Pivot) : Prop where
  split : ∃ e, u.stamp.Splits () (.inl b.x) (.inl b.y) e
  x : u.stamp.N () (.inl b.x) = none
  y : u.stamp.N () (.inl b.y) = none

/-- Joint book, also mixing both polarizations. -/
abbrev mix {o : u.Opens q h} (H : (u.diadem q h).Header o)
    (v : Face) (a : Schedule S.clock) :=
  H.edition (q.dyer h v (a.paint v))

abbrev folio (k : Crown (u.diadem q h)) (H : (u.diadem q h).Header k.opens) :
    q.Table h (u.A q h) :=
  { u.table k with book v paint := (H.edition (q.dyer h v paint)).chart }

theorem folio_eq {k : Crown (u.diadem q h)} {H : (u.diadem q h).Header k.opens}
    (aligned : k.Aligned H) :
    u.folio k H = u.table k := by
  have e : (u.folio k H).book = (u.table k).book :=
    funext fun _ => funext fun _ => aligned.chart _
  exact congrArg (fun b => { u.table k with book := b }) e

end Cue

/-- Approval basics for this application's Occurrences.
At an exchange the Header certificate is a separate hypothesis
if using `Ensemble` alone. -/
structure Ensemble (l : S.Scope p) (c : Census) : Prop where
  basic : c.Basic
  portrait : (l.setting Unit).Portrait
  worthy {u : Cue l} {q : l.Quake} {h} {k : Crown (u.diadem q h)} :
    u.Fits q → c.accept k → (u.table k).Worthy (c.emblem l)

namespace Ensemble

variable {c : Census} (e : Ensemble l c)
variable {u : Cue l} {q : l.Quake} {h : q.SoundWave}

include e

theorem issue (o : u.Opens q h) (hi : u.High c) :
    ∃ k : Crown (u.diadem q h), c.accept k :=
  e.basic.issue _ o (Diadem.high hi)

theorem ready (k : Crown (u.diadem q h)) : (u.A q h).WTReady :=
  ⟨inferInstanceAs (Subsingleton Unit), k.epoch.body, e.portrait⟩

end Ensemble
end Opera
end OAI.NumberTheory.Langlands.LatticeModifications
