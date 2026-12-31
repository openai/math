module

public import OAI.NumberTheory.Langlands.Matrix.Frobenius
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import OAI.NumberTheory.Langlands.Matrix.FrobeniusInnerProduct

/-!
# Real Hermitian space

Opening `Matrix.Norms.Frobenius` also gives matrices the corresponding
inner product. `OAI.Probability.Langlands.Herm ι` bundles complex Hermitian matrices with this
real inner product; `H.val` denotes the underlying matrix.
-/

@[expose] public section

noncomputable section

open scoped Matrix Matrix.Norms.Frobenius OAI.NumberTheory.Langlands.Matrix.Norms.Frobenius

namespace OAI.Probability.Langlands

/-- Hermitian matrices form a real subspace. -/
def Herm.space (ι : Type*) : Submodule ℝ (Matrix ι ι ℂ) where
  carrier := {A | A.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' := Matrix.IsHermitian.add
  smul_mem' x _ hy := Matrix.IsHermitian.smul hy (.all x)

/-- Real Hilbert space of Hermitian matrices (finite `ι`). -/
def Herm (ι : Type*) : Type _ := Herm.space ι

namespace Herm

open NumberTheory.Langlands

variable {ι : Type*}

/-- Underlying matrix. -/
def val (H : Herm ι) : Matrix ι ι ℂ := (show space ι from H).val

/-- Bundle a Hermitian matrix. -/
def mk (A : Matrix ι ι ℂ) (h : A.IsHermitian) : Herm ι := ⟨A, h⟩

@[simp] theorem val_mk (A : Matrix ι ι ℂ) (h : A.IsHermitian) : (mk A h).val = A := rfl

theorem isHermitian (H : Herm ι) : H.val.IsHermitian := (show space ι from H).property

theorem val_injective : Function.Injective (val (ι := ι)) := Subtype.val_injective

@[ext]
theorem ext {H G : Herm ι} : H.val = G.val → H = G := fun h ↦ val_injective h

@[simp]
theorem conjTranspose_val (H : Herm ι) : H.valᴴ = H.val := H.isHermitian

instance : AddCommGroup (Herm ι) := inferInstanceAs (AddCommGroup (space ι))
instance : Module ℝ (Herm ι) := inferInstanceAs (Module ℝ (space ι))
instance : TopologicalSpace (Herm ι) := inferInstanceAs (TopologicalSpace (space ι))

@[simp] theorem val_zero : (0 : Herm ι).val = 0 := rfl

@[simp] theorem val_add (H G : Herm ι) : (H + G).val = H.val + G.val := rfl

@[simp] theorem val_neg (H : Herm ι) : (-H).val = -H.val := rfl

@[simp] theorem val_sub (H G : Herm ι) : (H - G).val = H.val - G.val := rfl

@[simp] theorem val_smul (c : ℝ) (H : Herm ι) : (c • H).val = c • H.val := rfl

@[fun_prop] theorem continuous_val : Continuous (val (ι := ι)) :=
  continuous_subtype_val

/-- Forget Hermitian property. -/
def valL : Herm ι →L[ℝ] Matrix ι ι ℂ where
  toFun := val
  map_add' := val_add
  map_smul' := val_smul
  cont := continuous_val

@[simp] theorem coe_valL : (valL : Herm ι → _) = val := rfl

@[simp]
theorem val_sum {α : Type*} (s : Finset α) (f : α → Herm ι) :
    (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := map_sum valL f s

variable [Fintype ι]

instance : NormedAddCommGroup (Herm ι) :=
  inferInstanceAs (NormedAddCommGroup (space ι))

instance : InnerProductSpace ℝ (Herm ι) :=
  inferInstanceAs (InnerProductSpace ℝ (space ι))

instance : FiniteDimensional ℝ (Herm ι) :=
  inferInstanceAs (FiniteDimensional ℝ (space ι))

theorem norm_val (H : Herm ι) : ‖H.val‖ = ‖H‖ := rfl

theorem inner_eq_trace (H G : Herm ι) : inner ℝ H G = (H.val * G.val).trace.re := by
  change inner ℝ H.val G.val = _
  simpa only [conjTranspose_val] using Matrix.real_inner_eq_re_trace H.val G.val

variable [DecidableEq ι]

instance : One (Herm ι) := ⟨mk 1 Matrix.isHermitian_one⟩

omit [Fintype ι] in
@[simp] theorem val_one : (1 : Herm ι).val = 1 := rfl

end Herm

end OAI.Probability.Langlands
