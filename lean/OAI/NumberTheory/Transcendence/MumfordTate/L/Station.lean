module

public import OAI.NumberTheory.Transcendence.Compiler.Recipe.Defs
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Defs
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Tape

import OAI.NumberTheory.Transcendence.Shared.PolyAction.Basic

/-!
# Arithmetic stations (paper 1)

Station formulas polynomial over ℤ. Used for arithmetic, complex, and p-adic
programs. A script applies commands in column-action order (therefore evaluations
propagate backwards). The read and write index of each `Cmd` is available for
specifying particular loops in the complex analysis of the good version only.
The matrix of a station has no dependence on that index.

`Instr` packages an affine reader and a writer; it also describes a sheet
operation in flat coordinates. `Station` is data in raw coordinates, with
sheet idempotent matrices (treated as arbitrary in the definitions) and
variable de Rham parameter. Its evaluation along a tape is `Station.gate`.

This file includes basic naturality on base/cusp coefficients.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.L
open PolyAction
open scoped Matrix Kronecker

abbrev Op (T F : Type) := Compiler.Cmd (T ⊕ F) (F ⊕ T) F

structure Script (T F : Type) where
  len : ℕ
  op : ℕ → Op T F

/-- Degree at step i. -/
abbrev width (d i : ℕ) := if i = 0 then d else 2^i * d

@[simp] lemma width_zero (d : ℕ) : width d 0 = d := rfl

lemma width_eq (d i : ℕ) : width d i = 2^i * d := by
  by_cases h : i = 0 <;> simp [width, h]

lemma width_succ (d i : ℕ) : width d (i+1) = 2 * width d i := by
  rw [width_eq, width_eq, pow_succ', mul_assoc]

/-- Pair of state-poly and memory monomials. -/
abbrev PM (T F : Type) (d : ℕ) := Mon F d × Mon (T ⊕ F) d

abbrev St (F Sh : Type) (d i : ℕ) := Sh × Mon F (width d i)
abbrev Mem (T F : Type) (d i : ℕ) := Mon (T ⊕ F) (width d i)

/-- Matrix with the tape gate layout. -/
abbrev ScriptMat (T F Sh : Type) (d m len : ℕ) (K : Type) :=
  Matrix ((Fin m × St F Sh d len) × Mem T F d len)
         ((Fin m × St F Sh d 0) × Mem T F d 0) K

variable {T F Sh ι K L : Type}

def PM.exp {d : ℕ} (i : PM T F d) : F ⊕ T ⊕ F →₀ ℕ := i.1.val.sumElim i.2.val

/-- Affine reader and writer. -/
@[ext]
structure Instr (F K : Type) where
  r : F → K
  b : K
  w : F → K

namespace Instr

@[simps]
def map (I : Instr F K) (f : K → L) : Instr F L :=
  ⟨f ∘ I.r, f I.b, f ∘ I.w⟩

variable [Fintype F] [CommRing K] [CommRing L]
  (I : Instr F K) (op : Op T F) (a : K)

def read (y : F → K) := I.r ⬝ᵥ y + I.b

def action (y : F → K) (m : T ⊕ F → K) :=
  op.act (fun _ => I.read) (fun _ => I.w) a y m

/-- uncurried -/
def action₁ (x : F ⊕ T ⊕ F → K) : F ⊕ T ⊕ F → K :=
  let p := I.action op a (x ∘ Sum.inl) (x ∘ Sum.inr)
  Sum.elim p.1 p.2

open MvPolynomial

def poly : F ⊕ T ⊕ F → MvPolynomial (F ⊕ T ⊕ F) K :=
  (I.map C).action₁ op (C a) X

/-- Command matrix on state-poly and memory. Exact substitution on
monomials up to degree d in each, provided 2*d ≤ e; otherwise overflows
are dropped. -/
def mat (d e : ℕ) : Matrix (PM T F e) (PM T F d) K :=
  (subMat PM.exp PM.exp (I.poly op a))ᵀ

lemma map_read (f : K →+* L) (y : F → K) :
    f (I.read y) = (I.map f).read (f ∘ y) := by
  simp [read, dotProduct]

lemma map_action₁ (f : K →+* L) (x : F ⊕ T ⊕ F → K) (i) :
    f (I.action₁ op a x i) = (I.map f).action₁ op (f a) (f ∘ x) i := by
  cases op <;> cases i <;>
    simp [action₁, action, Compiler.Cmd.act, apply_ite f, map_read, Function.comp_assoc]

lemma map_poly (f : K →+* L) :
    MvPolynomial.map f ∘ I.poly op a = (I.map f).poly op (f a) := by
  funext i
  simp only [Function.comp_apply, poly, map_action₁, map_C]
  have h : (I.map (C (σ := F ⊕ T ⊕ F))).map (MvPolynomial.map f) =
      (I.map f).map C := by ext <;> simp
  rw [h, show MvPolynomial.map (σ := F ⊕ T ⊕ F) f ∘ X = X by ext; simp]

lemma map_mat (f : K →+* L) (d e : ℕ) :
    (I.mat op a d e).map f = (I.map f).mat op (f a) d e := by
  unfold mat
  rw [Matrix.transpose_map, map_subMat, ← map_poly]
  rfl

end Instr

/-- Pullback by an affine change of bottom coordinates. -/
def pull [Fintype F] [CommRing K] (d : ℕ) (M : Matrix F F K) (v : F → K) :=
  (affMat d M v)ᵀ

/-- Station in raw coordinates. -/
@[ext]
structure Station (T F Sh ι K : Type) where
  rd : F ⊕ T → K
  wd : F → K
  lbl : ι → K
  D : ι → Matrix Sh Sh K

namespace Station

@[simps]
def map (s : Station T F Sh ι K) (f : K → L) : Station T F Sh ι L :=
  ⟨f ∘ s.rd, f ∘ s.wd, f ∘ s.lbl, fun i => (s.D i).map f⟩

variable [CommRing K] [CommRing L] [Fintype T]

section

variable (s : Station T F Sh ι K) (z : T → K)

/-- Single-sheet sector. -/
def instr (r : ι) : Instr F K :=
  ⟨s.rd ∘ Sum.inl, (s.rd ∘ Sum.inr) ⬝ᵥ z + s.lbl r, s.wd⟩

lemma map_instr (f : K →+* L) (r : ι) :
    (s.instr z r).map f = (s.map f).instr (f ∘ z) r := by
  ext <;> simp [instr, dotProduct]

variable [Fintype F] [Fintype ι]

def mat (op : Op T F) (a : K) (d e : ℕ) :
    Matrix (Sh × PM T F e) (Sh × PM T F d) K :=
  ∑ r, s.D r ⊗ₖ (s.instr z r).mat op a d e

def steps (sc : Script T F) (a : ℕ → K) (d : ℕ) :
    Steps (St F Sh d) (Mem T F d) K :=
  fun i => layout (s.mat z (sc.op i) (a i) (width d i) (width d (i+1)))

lemma map_mat (f : K →+* L) (op : Op T F) (a : K) (d e : ℕ) :
    (s.mat z op a d e).map f = (s.map f).mat (f ∘ z) op (f a) d e := by
  ext i j
  simp only [mat, Matrix.map_apply, Matrix.sum_apply, map_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  change ((s.D r ⊗ₖ (s.instr z r).mat op a d e).map f) i j = _
  rw [map_tensor, Instr.map_mat, map_instr]
  rfl

lemma map_steps (f : K →+* L) (sc : Script T F) (a : ℕ → K) (d i : ℕ) :
    (s.steps z sc a d i).map f = (s.map f).steps (f ∘ z) sc (f ∘ a) d i :=
  congrArg layout (map_mat ..)

end

open PowerSeries

variable (s : Station T F Sh ι (PowerSeries K))

/-- Base change of a power series station. -/
def change (f : K →+* L) : Station T F Sh ι (PowerSeries L) :=
  s.map (PowerSeries.map f)

variable [Fintype F] [Fintype ι]
  (z : T → K) (sc : Script T F) (a : ℕ → K) (d : ℕ)

def program : Steps (St F Sh d) (Mem T F d) (PowerSeries K) :=
  s.steps (C ∘ z) sc (C ∘ a) d

lemma map_program (f : K →+* L) (i : ℕ) :
    (s.program z sc a d i).map (PowerSeries.map f) =
      (s.change f).program (f ∘ z) sc (f ∘ a) d i := by
  simp [program, change, map_steps, Function.comp_def]

variable [Fintype Sh] [DecidableEq T] [DecidableEq F] [DecidableEq Sh] (t : Tape K) (m : ℕ)

def gate : ScriptMat T F Sh d m sc.len K :=
  t.gate m sc.len (s.program z sc a d)

lemma map_gate (f : K →+* L) :
    (s.gate z sc a d t m).map f = (s.change f).gate (f ∘ z) sc (f ∘ a) d (t.map f) m := by
  simp only [gate, Tape.map_gate, map_program]

end Station
end OAI.NumberTheory.Transcendence.MumfordTate.L
