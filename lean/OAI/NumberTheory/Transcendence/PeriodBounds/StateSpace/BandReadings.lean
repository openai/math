module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.Reynolds

/-!
# Finite-band readings as inputs to *Arithmetic estimates* §E.2, §E.7

We keep the inputs v on the `dark` band [-R,0). `rawOn` for growing them,
`warmOn` for applying Reynolds, `warm` for the latter's limit.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit]

variable {ι : Type} {A : Arena} {R : ℕ}

@[simps] def Region.dark (R : ℕ) : Region := ⟨-R, 0, by omega⟩

abbrev innerLabels (ι : Type) (R : ℕ) := Labels ((Region.dark R).all ι)

/-- The statistic read on an enlarged band `B` (contains `dark`). -/
def DigitBand.focusHead {B : DigitBand ι} (h : (Region.dark R).all ι ≤ B)
    {Y : Type} (f : innerLabels ι R → Y) (x : Labels B) : Y × Labels (B.high (fun _ => 0)) :=
  let a := (B.cut ((Region.dark R).all ι).lo).split x
  let b := (finish h).split a.2
  (f b.1, b.2)

def diskHull {X : Type*} [MetricSpace X] [Space X] [WSpace X] (s : Set X) : Set X :=
  {x | ∀ t : Set X, IsClosed t → Geoconvex t → WClosed t → s ⊆ t → x ∈ t}

namespace StateSpace

/-- Single truncated reading. -/
def reading (A : Arena) (t : Therm) {X Y : Type} [Alphabet X] (f : X → Y) : A X :=
  A.shift (A.read f t.width) t.l

variable [Finite ι]

def Heats (t : Therm) (v : A (innerLabels ι R)) : Prop :=
  v ∈ diskHull {x | ∃ (Y : Type) (f : innerLabels ι R → Y), x = reading A t f}

open scoped Classical in
def rawOn (t : Therm) (v : A (innerLabels ι R)) (B : DigitBand ι) : A (Labels B) :=
  if h : (Region.dark R).all ι ≤ B then DigitBand.grow t h v else B.step A t 0

def raw (t : Therm) (v : A (innerLabels ι R)) (n : ℕ) : A (box ι n) :=
  rawOn t v (radial n)

def warmOn (t : Therm) (v : A (innerLabels ι R)) (B : DigitBand ι) : A (Labels B) :=
  Arena.reynolds t.u (rawOn t v B)

def warm (t : Therm) (v : A (innerLabels ι R)) : StateSpace A t ι :=
  ofVal (AmbientSpace.form t (fun n => warmOn t v (radial n)))

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
