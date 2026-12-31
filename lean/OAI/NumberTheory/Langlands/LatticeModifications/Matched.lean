module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Dab
public import OAI.NumberTheory.Langlands.LatticeModifications.Viewlet

/-!
# Matching curvature and voltage

Given badges and workers we compute a signed curvature vector for a wall scene,
and a correction to the swept potential. This definition concerns only
the static (typically limit) scene.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Wall

def Schedule.tolls {Leg : Type} {c : ClockData Leg}
    (s : Schedule c) (x : Badge → Chip) (P : Reserve) (A : Badges)
    (slot : ℕ) (side : Bool) : c.Panel → ℝ :=
  -c.signed (c.span fun j => s.dab x P (A.atSlot slot) (side,j))

namespace Viewlet

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} [Fintype I] [DecidableEq I] {Q : Shape (l.roster I)}

def Sees.named {w : Viewlet l y I} {v : Venue l y} {C : Scene Q l.field}
    (h : w.Sees v C) (i : I) (j : S.clock.Panel) : Q.Panel := by
  cases h
  exact ⟨i, (((y (w.slot i)).arr (w.side i)).panelEquiv.symm j)⟩

structure Matched (w : Viewlet l y I) (v : Venue l y) (s : Schedule S.clock)
    (x : Badge → Chip) (P : Reserve) (A : Badges) (C : Scene Q l.field)
    (weight : Q.Panel → ℝ) (V : C.Strings → ℝ) : Prop where
  curve (h : w.Sees v C) (i j) :
    weight (h.named i j) = s.tolls x P A (w.slot i) true j + s.tolls x P A (w.slot i) false j
  shift (h : w.Sees v C) (z : C.Strings) (e : ∀ i, (v.quake (w.slot i)).Pair) :
    (∀ i, h.atSlot i z = (e i).string (w.side i)) →
    V z = ∑ i, ∑ j, s.tolls x P A (w.slot i) (!w.side i) j *
      (v.quake (w.slot i)).vchg (e i) j * if w.side i then -1 else 1

end Viewlet
end OAI.NumberTheory.Langlands.LatticeModifications
