module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Macro
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E.Healthy

/-!
# Cues for macro plays

A cue is a prescription of static pivot directions as a function of
the active address row. A legitimate cue can be printed from a fixed
number (or several choices of number) of micro wires.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Physics Pitch _root_.Filter
open scoped _root_.Topology

variable {P : Seed} {I : Type} {U : UFrame I}

variable {f : Farm P U} {n : ℕ}

structure Cue (y : f.State) where
  b : Ori
  k : Bool
  tag (i : I) : (P.ι → (f i).W) → (f i).g.S.Flag (y i).room

namespace Cue

variable {y : f.State} (q : Cue y)

/-- Address tag. -/
def cue (i : I) (a : (f i).g.Addr) :=
  q.tag i (if q.k then (f i).row q.b a else 0)

/-- Etched by this micro sensor. -/
def Etched (w : Sensor (Fin n)) :=
  ∀ᶠ i in U.f, ∃ h : n ≤ (f i).m, ∀ r,
    q.tag i r = (f i).g.S.run ((y i).enlarge h) ((y i).kit.read q.b r w)

def Valid := ∃ n ≥ 2, ∃ w : Sensor (Fin n), q.Etched w

/-- Reading arbitrary rows. -/
def read (v : Visit y) (r : v.cal.Row) : v.Movie :=
  fun i => (v.stage i).draw (fun j => q.tag i (r ⟨i,j⟩))

/-- Reading at an address family. -/
def sound (v : Visit y) (a : v.Addr) : v.Movie :=
  fun i => (v.stage i).draw (q.cue i ∘ a i)

end Cue

namespace Farm

variable (y : f.State)

open scoped Classical in
/-- Pad cue on a fixed number of wires. -/
def pad (n : ℕ) (b : Ori) (k : Bool) (x : VecN n) : Cue y where
  b := b
  k := k
  tag i r :=
    if h : n ≤ (f i).m then
      if hw : ∃ w : Sensor (Fin n), w.vec b = x then
        (f i).g.S.run ((y i).enlarge h) ((y i).kit.read b r hw.choose)
      else 0
    else 0

/-- Axis cue, independent of number of wires. -/
def knob (b : Ori) (k : Bool) (l : ℕ) (z : ℂ) : Cue y where
  b := b
  k := k
  tag i r :=
    if h : l < (f i).m then
      (y i).kit.read b r (.dial (⟨l,h⟩ : Fin (f i).m) b z)
    else 0

end Farm

/-- Macro play API, at one farm. -/
structure Plays (y : f.State) : Prop where
  pad {n : ℕ} : 2 ≤ n → ∀ (b k) (x : VecN n), x ≠ 0 → (Farm.pad y n b k x).Valid
  knob (b k l z) : (Farm.knob y b k l z).Valid
  sound {q : Cue y} : q.Valid → ∀ v, v.Good → ∀ a, Star U (q.sound v a)
  charts (v : Visit y) (Y : v.Movie) {n : ℕ}
    {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] [FiniteDimensional ℂ M]
    (c : Cast v n M) :
    Located U Y v.anchor → ∀ᶠ b in Bins.many U, c.Wins Y b
  single (v : Visit y) {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (c : Cast v n M) (b m) (x : VecN n) : x ≠ 0 → ∃ d, c.tell d (c.engine.line b m x)
  pad_focus (v : Visit y) {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (c : Cast v n M) {a m} : c.Focus a m → 2 ≤ n →
    ∀ (b : Ori) (k : Bool) (x : VecN n), x ≠ 0 →
      c.tell ((Farm.pad y n b k x).sound v a) (c.engine.line b (if k then m else 0) x)
  knob_focus (v : Visit y) {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
    (c : Cast v n M) {a m} : c.Focus a m →
    ∀ (b : Ori) (k : Bool) (l : Fin n) (z : ℂ), z ≠ 0 →
      c.tell ((Farm.knob y b k l z).sound v a)
        (c.engine.line b (if k then m else 0) (z • Physics.axis l))

class Acting : Prop where
  plays {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U} : f.Healthy → ∀ y : f.State, Plays y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
