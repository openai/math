module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Pivot
public import OAI.NumberTheory.Langlands.Noise.Double
public import OAI.Probability.Langlands.CovarianceOuterProducts

/-!
# Physical instrument

Auxiliary registers consist of a fixed stack and a spare copy. A reading
wire is addressed visually by a complex vector, and implemented by an axis
wire after a frame gate on the registers.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Physics

open ArithmeticGeometry.Langlands

open EN Noise Probability.Langlands.Cov Fwd

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

/-- Stationary hardware. -/
structure Instrument (s : Setup E K) (υ : Type) [Fintype υ] where
  k : ℕ
  D : ℕ
  S : Static
  C : Climate S
  A : Alphabet
  p : Port (GroupLab (Word K k) υ) A

/-- A stack and a spare stack. -/
abbrev Aux (W : Type) [Finite W] [Nonempty W] (ι : Type) [Fintype ι] :=
  (GroupLab W ι).prod (GroupLab W ι)

variable {s : Setup E K} {υ ι : Type} [Fintype υ] [Fintype ι] [DecidableEq ι]

def axis (i : ι) : Vec ι := EuclideanSpace.single i (1 : ℂ)

/-- Visual frame action (covector then vector). -/
def sight (F : Frame ι) : Ori → Frame ι
  | .low => star F
  | .high => F⁻¹

/-- Auxiliary wire index and optional frame. -/
structure Sensor (ι : Type) [Fintype ι] [DecidableEq ι] where
  slot : ι
  frame : Option (Frame ι)

namespace Sensor

def vec (w : Sensor ι) (b : Ori) : Vec ι :=
  match w.frame with
  | none => axis w.slot
  | some F => ev (sight F b) (axis w.slot)

/-- Bare axis wire. -/
def bare (i : ι) : Sensor ι := ⟨i, none⟩

@[simp] theorem vec_bare (i : ι) (b : Ori) : (bare i).vec b = axis i := rfl

def scalarFrame (ι : Type) [Fintype ι] [DecidableEq ι] (z : ℂ) : Frame ι :=
  if h : z ≠ 0 then
    ⟨z • 1, z⁻¹ • 1, by simp [smul_smul, h], by simp [smul_smul, h]⟩
  else 1

/-- A complex multiple of an axis; implemented by a gate acting
factorwise, so the reading is stable when adding spare factors. -/
def dial (i : ι) (b : Ori) (z : ℂ) : Sensor ι :=
  ⟨i, some (scalarFrame ι (match b with
    | .low => star z
    | .high => z⁻¹))⟩

end Sensor

/-- Full register cabling. -/
def auxSelect (W : Type) [Finite W] [Nonempty W] {κ : Type} [Fintype κ]
    (e : κ ↪ ι) : Port (Aux W κ) (Aux W ι) :=
  (wireSelect W e).prod (wireSelect W e)

/-- Window on the main auxiliary only. -/
def bank (W : Type) [Finite W] [Nonempty W] {κ : Type} [Fintype κ]
    (e : κ ↪ ι) : Port (GroupLab W κ) (Aux W ι) :=
  (wireSelect W e).trans (.left _ _)

namespace Instrument

variable (d : Instrument s υ)

abbrev W := Word K d.k

abbrev Row := υ → d.W

abbrev pal := palette s d.k d.D

abbrev Lab (ι : Type) [Fintype ι] := d.A.prod (Aux d.W ι)

structure Ready : Prop where
  climate : d.C.Valid
  positive : 0 < d.k
  den : Den d.k d.D

def red (c : E) : d.W := Word.red d.k (s.τ c)

def Modest (c : E) : Prop := ∃ D, Den d.k D ∧ Coeff s d.k D c

/-- Port read after the frame gate. -/
def eye (w : Sensor ι) : Port (WordLab d.W) (Aux d.W ι) :=
  let axis := (wireCoord d.W w.slot).trans (.left _ _)
  match w.frame with
  | none => axis
  | some F => axis.trans (d.pal.doubleGate F).symm.port

/-- Single reading direction. -/
def read (b : Ori) (r : d.Row) (w : Sensor ι) : d.S.Flag (d.Lab ι) :=
  d.S.run (plug _ (d.eye w)) (pivot d.C d.p b r)

/-- Joint reading on main stack wires, bare axes. -/
def sheet {κ : Type} [Fintype κ] (b : Ori) (r : κ → d.Row) (e : κ ↪ ι) :
    d.S.Flag (d.Lab ι) :=
  d.S.run (plug _ (bank d.W e)) (stack d.C d.p b r)

/-- Two independent passive baths, using always a fixed list of levels. -/
def pool (l : ι → ℕ) (P Q : Point ι) : State d.C.G (Aux d.W ι) :=
  d.pal.profile d.C.G l P ⊗ₑ d.pal.profile d.C.G l Q

/-- Static profile, spare moored at identity. -/
def water (l : ι → ℕ) (P : Point ι) : d.S.Flag (Aux d.W ι) :=
  (d.C.embed (d.pool l P 1)).scale (temp d.W)

end Instrument

end OAI.NumberTheory.Langlands.GaloisReciprocity.Physics
