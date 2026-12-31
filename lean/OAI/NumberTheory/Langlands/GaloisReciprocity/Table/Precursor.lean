module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Letter
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Pen
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.Tune
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Line

/-!
# Chamber precursors
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Chamber Filter ProbabilityTheory

variable {I : Type} {U : UFrame I} {R : Type} [CommRing R] {k : ℕ}
variable (b : Rig U R (Pen k))

/-- Stage the rig with a new Pane type for each reading. -/
def stage (pane : I → Type) : Rig U R (Pen k) :=
  ⟨fun i => { b i with Pane := pane i }⟩

abbrev Original := ∀ i, (b i).S.Flag (b i).Label

def normal (D : Original b) (v : ℝ) : Prop :=
  (stage b (fun _ => Unit)).Gauss (fun i _ => D i) v

variable (L : Type) [CompleteLattice L] [Ranked L] [CutOK L]

/-- Voices for one scene, with sensors and column kick. For dry voices only the
pitch-zero sensor is used. -/
structure Trio where
  pane : I → Type
  V : Voice (stage b pane) L
  u : ℤ → (stage b pane).Sensor
  q : (stage b pane).Kick

variable {b L}

namespace Trio
variable (d : Trio b L)

abbrev rig := stage b d.pane

def fixed (D : Original b) : Score2 L := d.V.out (fun i _ => D i)

def row (g : b.Auto) (j : ℤ) : Score2 L :=
  d.V.out (d.rig.move g (d.rig.row .z (d.u j)))

def col (g : b.Auto) : Score2 L :=
  d.V.out (d.rig.move g (d.rig.col .u d.q))

variable [Finite R]

structure Dry (r : ℝ) : Prop where
  tuned : d.V.Tuned r
  hidden : d.V.Hidden
  sensor : d.V.Row .z (d.u 0)
  kick : d.V.Column .u d.q

structure Wet (r : ℝ) (c : ℤ → R) (N : ℕ) : Prop where
  tuned : d.V.Tuned r
  sensor (j) : d.V.Row .z (d.u j)
  kick : d.V.ok (d.rig.col .u d.q)
  period (j : ℤ) : d.V.out (d.rig.row .z (d.u (j+N))) = d.V.out (d.rig.row .z (d.u j))
  interact (j a h) : ∃ v : d.rig.Line .z, v.Lifts (mark a (c j) h) ∧
    d.rig.PairLower (v.endpoint (d.u j)) (d.rig.col .u d.q) 0

end Trio

variable {A : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith} [A.Full] {P : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimePlaces A} {l : ℝ}

/-- Voices as above for all dry and wet readings in the broad terrain. -/
structure Precursor (t : Terrain) (T : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape P l) (b : Rig U R (Pen k)) where
  d (i : Page t l) : Trio b (dry T i)
  w (i : Page t l) (s : Glass t) : Trio b (wet T i s)

namespace Precursor
variable {t : Terrain} {T : _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape P l} (X : Precursor t T b)

def fixed (D : Original b) (z : ℝ) : Letter t T :=
  ⟨fun i => ((X.d i).fixed D).ge z, fun i s _ => ((X.w i s).fixed D).ge z⟩

def row (g : b.Auto) (z : ℝ) : Letter t T :=
  ⟨fun i => ((X.d i).row g 0).ge z, fun i s j => ((X.w i s).row g j).ge z⟩

def col (g : b.Auto) (z : ℝ) : Letter t T :=
  ⟨fun i => ((X.d i).col g).ge z, fun i s _ => ((X.w i s).col g).ge z⟩

variable [Finite R]

structure Laws (r : ℝ) (c : Nat.Primes → ℤ → R) : Prop where
  dry (i) : (X.d i).Dry r
  wet (i s) : (X.w i s).Wet r (c s.p) t.N
  backed {D v} : normal b D v → 0 < v → ∀ z, (X.fixed D z).Backed
    ((gaussianReal 0 v.toNNReal).real (Set.Ici z))
  row_bill (g z) : (X.row g z).Bill
  col_bill (g z) : (X.col g z).Bill
  row_travels (g z) : (X.row g z).Travels
  col_travels (g z) : (X.col g z).Travels
  currents (g z) : (X.row g z).Currents
  moves (g z) : (X.row g z).Moves

end Precursor

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
