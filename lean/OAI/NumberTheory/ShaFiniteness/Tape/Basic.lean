module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Part
public import OAI.NumberTheory.ShaFiniteness.FS.Square
public import OAI.NumberTheory.ShaFiniteness.Tape.History
public import OAI.NumberTheory.ShaFiniteness.Tape.Delay

/-!
# Vertical arithmetic on the tape (definitions)

See also `OAI.NumberTheory.ShaFiniteness.Tape.Theory` for the specification and index to the API.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.ShaFiniteness
open Filter Topology OAI.NumberTheory.HeckeWeil.AR
variable {D : Script}

namespace Square

variable (S : Square D)

/-- Section systems (also allowing non-neutral). -/
abbrev Sections := ∀ w : ℝ, (S.V w).obj.Cut

/-- Sections (not necessarily neutral) forming a module for vertical scalars. -/
def Module (T : S.Sections) : Prop :=
  ∀ ⦃f : D.R⦄, f.Good D.n → f.Scalar → ∀ ⦃w w'⦄, w + f.cost D.n ≤ w' →
    (S.send f w w').map (T w) ≤ T w'

/-- Membership is reflected by prefix. -/
def PrefixClosed (T : S.Sections) : Prop :=
  ∀ ⦃w w'⦄, w ≤ w' → (S.send 1 w w').comap (T w') = T w

/-- The scalar module generated in width `s` by `T s`. -/
def gen (T : S.Sections) (s : ℝ) : S.Sections :=
  fun w => ⨆ (f : D.R) (_ : f.Good D.n) (_ : f.Scalar) (_ : s + f.cost D.n ≤ w),
    (S.send f s w).map (T s)

/-- Sequence of cuts in reserved slots. -/
abbrev LongSeq := ∀ n, (S.slot (S.long n)).obj.Cut

def evalLong (T : S.Sections) : S.LongSeq :=
  fun n => (S.ev _ _).map (T ((n : ℕ) + 1 : ℝ))


/-- Stage motion for vertical towers (no twists). -/
abbrev vertMotion (v : AllVPlace D.K) : S.W.C.Motion :=
  S.W.C.trivialMotion v.2.weight v.2.weight_pos

end Square

/-- Vertical arithmetic built from a basic square, in arity one. Raw data for defining the
objects; the laws are bundled separately in `Tape.Valid`. The register lives in category
`catR`, but section cuts, digit cuts, and windows of vertical towers all live in the square's
horizontal category `S.W.C`. -/
structure Tape (S : Square D) where
  catR : Stage
  [fullR : catR.Full]
  Reg : catR.Obj
  /-- Read a generic cut off a sequence of slot cuts. -/
  take : S.LongSeq → Reg.Cut
  act : D.R → (Reg ⟶ₒ Reg)
  vert (v) : Tower (S.vertMotion v)
  put (v) (w) : (S.V w).obj →+ vert v
  /-- The q-radix map to depth `d`. -/
  digit (q : Nat.Primes) (d w) : (S.V w).obj ⟶ₒ (S.V d).obj
  /-- The vertical operation on the digit. -/
  digAct (q : Nat.Primes) (d) : D.R → ((S.V d).obj ⟶ₒ (S.V d).obj)

attribute [instance] Tape.fullR

namespace Tape

variable {S : Square D} (t : Tape S)

abbrev Cut := t.Reg.Cut
abbrev Hist := History D.K t.Cut

/-- The generic cut. -/
def generic (T : S.Sections) : t.Cut := t.take (S.evalLong T)

/-- Generated cut. -/
def span (T : S.Sections) (s : ℝ) : t.Cut := t.generic (S.gen T s)

/-- The largest neutral module of generic cut ≤ X. -/
def sat (X : t.Cut) : S.Sections :=
  ⨆ T, ⨆ (_ : S.Module T) (_ : ∀ w, (S.V w).deg (T w) = 0) (_ : t.generic T ≤ X), T

/-- Finite vertical height. Implies X itself is generic. -/
def Small (X : t.Cut) : Prop :=
  ∃ h : ℝ, ∀ w : ℝ, w * len X ≤ len (t.sat X w) + h

/-- Vertical height, for `Small` cuts. -/
def ht (X : t.Cut) : ℝ :=
  ⨆ w : ℝ, w * len X - len (t.sat X w)

def Cheap (X : t.Cut) : Prop :=
  t.Small X ∧ t.ht X = 0

/-- The admissible cut lattice. -/
def Adm (X : t.Cut) : Prop :=
  X ∈ closure {Y | t.Small Y}

/-- The digit readout of a register cut. Defined by images on saturated sections and
passage to the limit from small cuts. -/
def read (q : Nat.Primes) (d : ℝ) (X : t.Cut) : (S.V d).obj.Cut :=
  limUnder (𝓝[{Y | t.Small Y}] X)
    (fun Y => ⨆ w, (t.digit q d w).map (t.sat Y w))

/-- Local reduction of an admissible cut, on the full tower. -/
def red (v : AllVPlace D.K) (X : t.Cut) : (t.vert v).Sub := by
  classical
  exact if t.Adm X then Classical.epsilon fun U =>
    ∀ d : ℝ, 0 ≤ d →
      let L : (t.vert v).Lat := 0
      ∀ x : t.vert v,
        (∃ y ∈ L, y ∈ U ∧ x - y ∈ L.down d) ↔
        ∃ z ∈ t.read v.1 d X, x - t.put v d z ∈ L.down d
  else ⊥

/-- One move on a vertical lattice. -/
def step (v : AllVPlace D.K) (X : t.Cut) (d : ℝ) (L : (t.vert v).Lat) :
    (t.vert v).Lat :=
  (t.red v X).part L (L.down d)

/-- Constrained lattice. -/
def lat (B : t.Hist) (v : AllVPlace D.K) : (t.vert v).Lat := by
  classical
  exact B.foldr (fun m L => if m.v = v then t.step v m.X m.d L else L) 0

/-- The vertical index loss on the cut at a place, before place weight. -/
def loss (B : t.Hist) (v : AllVPlace D.K) (X : t.Cut) : ℝ :=
  (t.red v X).idx 0 (t.lat B v)

/-- The history-modified vertical degree, for `Small` cuts. -/
def deg (B : t.Hist) (X : t.Cut) : ℝ :=
  -t.ht X - ∑ᶠ v, v.2.weight * t.loss B v X

/-- Sections satisfying constraints. -/
def sol (B : t.Hist) : S.Sections :=
  fun w => sSup {Y | ∀ x ∈ Y, ∀ v, t.put v w x ∈ t.lat B v}

/-- Saturated constrained sections of a cut. -/
def sec (B : t.Hist) (X : t.Cut) : S.Sections :=
  fun w => t.sol B w ⊓ t.sat X w

def delay (B : t.Hist) : Delay t.Cut where
  Small := t.Small
  deg := t.deg B
  value := fun w => len (t.sol B w)

/-- Optimizer at delay s. -/
def Opt (B : t.Hist) (s : ℝ) (X : t.Cut) : Prop :=
  t.Small X ∧ t.deg B X + s * len X = len (t.sol B s)

/-- Greatest optimizer at delay s. -/
def hn (B : t.Hist) (s : ℝ) : t.Cut := (t.delay B).leader s

/-- Invariance of a cut under an operator. -/
def Stable (f : D.R) (X : t.Cut) : Prop := (t.act f).map X ≤ X

/-- Spectator invariance. -/
def Sp (X : t.Cut) : Prop :=
  ∀ ⦃f : D.R⦄, f.Good D.n → f.Pure → t.Stable f X

end Tape
end OAI.NumberTheory.ShaFiniteness
