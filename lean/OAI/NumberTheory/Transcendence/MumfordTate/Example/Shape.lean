module

public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Sys

/-!
# Comparison systems for a row of logarithms

For the relative logarithms examples in paper 1, here are matrices and
Hodge systems spelling out what we will show in suitable Betti/de Rham
bases. The Hodge system encodes a mixed Hodge structure via the Deligne
bigrading. We use the general language of triangular Tate matrices
from paper 2. We also specify the group-`shape` we will show to be the
entire Mumford–Tate group when the logarithms along with 2πi are linearly
independent.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open MixedTate Groups Matrix

variable {ι : Type} [DecidableEq ι]

/-- Matrix on Option-indexed homology coordinates. `none` is the Tate direction;
`some i` the path directions. -/
def shape (a : ℂ) (b : ι → ℂ) : Matrix (Option ι) (Option ι) ℂ :=
  of fun i j => i.elim (j.elim a b) (fun _ => if i = j then 1 else 0)

section
variable (a c : ℂ) (b d : ι → ℂ)

@[simp] lemma shape_none (j) : shape a b none j = j.elim a b := rfl

@[simp] lemma shape_some (i j) :
    shape a b (some i) j = if some i = j then 1 else 0 := rfl

@[simp] lemma shape_one : shape 1 (0 : ι → ℂ) = 1 := by
  apply Matrix.ext
  rintro (_|i) (_|j) <;> simp [one_apply]

variable [Fintype ι]

lemma shape_mul : shape a b * shape c d = shape (a * c) (a • d + b) := by
  apply Matrix.ext
  rintro (_|i) (_|j) <;> simp [mul_apply, Fintype.sum_option]

end
variable [Fintype ι]

def element (a : ℂˣ) (b : ι → ℂ) : GL (Option ι) ℂ where
  val := shape a b
  inv := shape (↑a)⁻¹ (-((a : ℂ)⁻¹ • b))
  val_inv := by simp [shape_mul, smul_smul]
  inv_val := by simp [shape_mul]
section
variable (a c : ℂˣ) (b d : ι → ℂ)

lemma element_val : (element a b).val = shape a b := rfl

@[simp] lemma element_one : element 1 (0 : ι → ℂ) = 1 := Units.ext shape_one

lemma element_mul :
    element a b * element c d = element (a * c) ((a : ℂ) • d + b) :=
  Units.ext (shape_mul ..)

lemma element_inv :
    (element a b)⁻¹ = element a⁻¹ (-((a : ℂ)⁻¹ • b)) := by
  apply Units.ext
  rw [element_val, Units.val_inv_eq_inv_val (α := ℂ)]
  rfl

end

variable (ι) in
/-- All matrices of the shape with nonzero determinant. -/
def group : Subgroup (GL (Option ι) ℂ) where
  carrier := Set.range (fun p : ℂˣ × (ι → ℂ) => element p.1 p.2)
  one_mem' := ⟨(1, 0), element_one⟩
  mul_mem' := by
    rintro _ _ ⟨_,rfl⟩ ⟨_,rfl⟩
    exact ⟨(_,_), (element_mul ..).symm⟩
  inv_mem' := by
    rintro _ ⟨_,rfl⟩
    exact ⟨(_,_), (element_inv ..).symm⟩

lemma group_eq_range : (group ι : Set (GL (Option ι) ℂ)) =
    Set.range (fun p : ℂˣ × (ι → ℂ) => element p.1 p.2) := rfl

lemma element_mem (a : ℂˣ) (b : ι → ℂ) : element a b ∈ group ι := ⟨(a,b), rfl⟩

variable (logs : ι → ℂ)

/-- The triangular comparison matrix on homology in our example. -/
def matrix : TMatrix (Option ι) where
  deg i := i.elim 1 (fun _ => 0)
  P := element tatePeriodUnit logs
  triangular := by
    rw [element_val]
    rintro (_|i) (_|j) <;> simp

lemma matrix_deg (i) : (matrix logs).deg i = i.elim 1 (fun _ => 0) := rfl

lemma matrix_P : (matrix logs).P = element tatePeriodUnit logs := rfl

lemma grade_matrix (a : ℂˣ) : gradeUnit (matrix logs).deg a = element a 0 := by
  apply Units.ext
  rw [gradeUnit_val, element_val]
  apply Matrix.ext
  rintro (_|i) (_|j) <;> simp [diagonal_apply, matrix_deg]

/-- The corresponding Hodge comparison system. -/
def system : HSys (Option ι) := (matrix logs).toSys

lemma system_P : (system logs).P = element tatePeriodUnit logs := rfl

lemma system_T (t : HT) :
    (system logs).T t =
      element (t.1 * t.2)⁻¹ (((t.1 * t.2 : ℂ)⁻¹ - 1) • (tatePeriod⁻¹ • logs)) := by
  rw [system, TMatrix.toSys_T, grade_matrix, matrix_P, element_inv, element_mul, element_mul]
  congr 1
  · rw [mul_comm _ tatePeriodUnit, mul_inv_cancel_left]
  rw [sub_smul]
  simp [smul_smul, mul_comm, sub_eq_add_neg]

/-- The row that is ultimately to be proved algebraically independent. -/
def row (i : Option ι) : ℂ := i.elim tatePeriod logs

lemma system_row (i) : (system logs).P none i = row logs i := rfl

variable (ι)

-- Coordinate inclusion of Tate and projection onto copies of ℚ(0).
def inc : Matrix (Option ι) Unit ℂ := of fun i _ => i.elim 1 (fun _ => 0)

def proj : Matrix ι (Option ι) ℂ := of fun i j => if some i = j then 1 else 0

/-- Direct sum of the two graded pieces. -/
def graded : HSys (Unit ⊕ ι) := hTate.sum (RSys.trivialSys qbar HT ι)

variable {ι}

/-- Explicit two-step filtration and extension description. -/
structure ExtensionShape (X : HSys (Option ι)) : Prop where
  mono : hTate.IsHom X (inc ι)
  mono_dR : hTate.dR X (inc ι) = inc ι
  mono_inj : Function.Injective (inc ι).mulVec
  epi : X.IsHom (RSys.trivialSys qbar HT ι) (proj ι)
  epi_dR : X.dR (RSys.trivialSys qbar HT ι) (proj ι) = proj ι
  epi_surj : Function.Surjective (proj ι).mulVec
  exact_seq : Function.Exact (inc ι).mulVec (proj ι).mulVec
  weight (w) : X.W id w =
    if 0 ≤ w then ⊤ else if -2 ≤ w then LinearMap.range (inc ι).mulVecLin else ⊥
  F_zero (x) : x ∈ X.F id 0 ↔ X.P.val none ⬝ᵥ x = 0
  F_one_dual : X.dual.FdR id 1 = Submodule.span ℂ {Pi.single none 1}

end OAI.NumberTheory.Transcendence.MumfordTate.Example
