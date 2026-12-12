module

public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Unitary
public import OAI.NumberTheory.Transcendence.Schanuel.Interpolation.Veronese
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import OAI.NumberTheory.Transcendence.Shared.Matrix.Exp

/-!
# Dilation of a graded operator

A small degree-raising matrix is induced on a graded subquotient by a tensor product of a
unitary matrix and a shift. The intertwining relation passes to the exponential.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Interpolation

open Matrix Metric Filter Topology
open scoped Matrix.Norms.Frobenius
open scoped Kronecker

section

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-- Intertwining analytic exponentials. -/
theorem through_exp {X : Matrix α α ℂ} {Y : Matrix β β ℂ}
    {J : Matrix α β ℂ} (h : X * J = J * Y) :
    NormedSpace.exp X * J = J * NormedSpace.exp Y := by
  have pow (n : ℕ) : X^n * J = J * Y^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_assoc, h,
        ← Matrix.mul_assoc, ih, Matrix.mul_assoc]
  have cX : Continuous (fun A : Matrix α α ℂ => A * J) := by fun_prop
  have cY : Continuous (fun B : Matrix β β ℂ => J * B) := by fun_prop
  refine tendsto_nhds_unique ((cX.tendsto _).comp (MExp.hasSum X).tendsto_sum_nat)
    (((cY.tendsto _).comp (MExp.hasSum Y).tendsto_sum_nat).congr (fun n => ?_))
  simp only [Function.comp_apply, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.smul_mul, Matrix.mul_smul, pow]

private theorem shrink {f : α → β} (hf : Function.Injective f)
    (U : Matrix β β ℂ) :
    ‖U.submatrix f f - 1‖ ≤ ‖U - 1‖ := by
  rw [Matrix.frobenius_norm_def, Matrix.frobenius_norm_def]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  have aux (w : β → ℝ) (hw : ∀ i, 0 ≤ w i) : (∑ i, w (f i)) ≤ ∑ i, w i := by
    rw [← Finset.sum_image hf.injOn]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun i _ _ => hw i)
  refine le_trans ?_ (aux _ (fun _ => by positivity))
  refine Finset.sum_le_sum fun i _ => le_trans ?_ (aux _ (fun _ => by positivity))
  simp only [Matrix.sub_apply, submatrix_apply, Matrix.one_apply, hf.eq_iff, le_refl]

end

variable {α : Type} {d : ℕ}

local notation "Mat" I:max => Matrix I I ℂ

@[expose] section

variable (g : α → Fin d)

/-- The middle slots: the tails of the α many strings. -/
abbrev Web := {p : (α × Fin d) // g p.1 ≤ p.2}

/-- Designated slot of letter i. -/
def spot (i : α) : Web g := ⟨(i, g i), le_rfl⟩

theorem spot_inj : Function.Injective (spot g) :=
  (show Function.LeftInverse (fun p => p.val.1) (spot g) from fun _ => rfl).injective

variable [Fintype α] [DecidableEq α]

/-- Coordinate inclusion Web → all. -/
def joined : Matrix (α × Fin d) (Web g) ℂ :=
  (1 : Mat (α × Fin d)).submatrix id (↑)

/-- Coordinate projection Web → α. -/
def viewed : Matrix α (Web g) ℂ :=
  (1 : Mat (Web g)).submatrix (spot g) id

/-- The two intertwinings. -/
structure Laced (U : Mat (α × Fin d)) (V : Mat (Web g)) (H : Mat α) : Prop where
  join : U * joined g = joined g * V
  view : H * viewed g = viewed g * V

/-- Restrict to Web, then project. -/
def Linked (U : Mat (α × Fin d)) (H : Mat α) : Prop :=
  ∃ V, Laced g U V H

end

variable [Fintype α] [DecidableEq α] {g : α → Fin d}

theorem Linked.one : Linked g 1 1 := ⟨1, by constructor <;> simp⟩

variable {U U' : Mat (α × Fin d)} {V : Mat (Web g)} {H H' : Mat α}

theorem Linked.mul (h : Linked g U H) (h' : Linked g U' H') :
    Linked g (U * U') (H * H') :=
  let ⟨V,h⟩ := h
  let ⟨V',h'⟩ := h'
  ⟨V * V', by rw [Matrix.mul_assoc,h'.join, ← Matrix.mul_assoc,h.join, Matrix.mul_assoc],
    by rw [Matrix.mul_assoc,h'.view, ← Matrix.mul_assoc,h.view, Matrix.mul_assoc]⟩

theorem Linked.smul (h : Linked g U H) (s : ℂ) : Linked g (s • U) (s • H) :=
  let ⟨V,h⟩ := h
  ⟨s • V, by rw [Matrix.smul_mul, h.join, Matrix.mul_smul],
    by rw [Matrix.smul_mul, h.view, Matrix.mul_smul]⟩

theorem Linked.exp (h : Linked g U H) :
    Linked g (NormedSpace.exp U) (NormedSpace.exp H) :=
  let ⟨_,h⟩ := h
  ⟨_, through_exp h.join, through_exp h.view⟩

theorem Laced.threads (h : Laced g U V H) :
    V = U.submatrix (↑) (↑) := by
  ext i j
  have z := congr($(h.join) i.val j)
  simpa [Matrix.mul_apply, joined, Matrix.one_apply, (Subtype.val_injective).eq_iff] using z.symm

theorem Laced.core (h : Laced g U V H) :
    H = V.submatrix (spot g) (spot g) := by
  ext i j
  have z := congr($(h.view) i (spot g j))
  simpa [Matrix.mul_apply, viewed, Matrix.one_apply, (spot_inj g).eq_iff] using z

theorem Laced.smaller (h : Laced g U V H) : ‖V - 1‖ ≤ ‖U - 1‖ := by
  rw [h.threads]; exact shrink Subtype.val_injective _

theorem Linked.smaller (h : Linked g U H) : ‖H - 1‖ ≤ ‖U - 1‖ := by
  obtain ⟨V,h⟩ := h
  rw [h.core]
  exact (shrink (spot_inj g) V).trans h.smaller

private theorem links {S A : Mat α}
    (h : ShiftHomog (fun j => ((g j).val : ℤ)) (fun j => ((g j).val : ℤ)) 1 A)
    (e : ∀ i j, g j < g i → S i j = A i j) :
    Linked g (S ⊗ₖ stem d) A := by
  let U := S ⊗ₖ stem d
  have zero (r s : α × Fin d)
      (hrs : ((g s.1).val : ℤ) - s.2.val < ((g r.1).val : ℤ) - r.2.val) : U r s = 0 := by
    change S r.1 s.1 * stem d r.2 s.2 = _
    rw [stem_apply]
    split
    · rw [e _ _ (by omega), @h r.1 s.1 (by beta_reduce; omega), zero_mul]
    · exact mul_zero _
  let V : Mat (Web g) := U.submatrix (fun i : Web g => i.val) (↑)
  change Linked g U A
  refine ⟨V, ?_, ?_⟩
  · ext r j
    by_cases hr : g r.1 ≤ r.2
    · lift r to Web g using hr
      simp [joined, V, Matrix.mul_apply, Matrix.one_apply, Subtype.val_injective.eq_iff]
    · have ne (i : Web g) : r ≠ i.val := by rintro rfl; exact hr i.property
      have zu : U r j = 0 := zero _ _ (by have := j.property; omega)
      simp [joined, Matrix.mul_apply, Matrix.one_apply, ne, zu]
  · ext i j
    by_cases hj : j.val.2 = g j.val.1
    · obtain ⟨k,rfl⟩ : ∃ k, spot g k = j :=
        ⟨_, Subtype.ext (Prod.ext rfl hj.symm)⟩
      simp [viewed, V, Matrix.mul_apply, Matrix.one_apply, (spot_inj g).eq_iff]
      change A i k = S i k * stem d (g i) (g k)
      rw [stem_apply]
      split
      · rw [mul_one,e _ _ (by omega)]
      · rw [@h i k (by beta_reduce; omega), mul_zero]
    · have ne (k) : spot g k ≠ j := by rintro rfl; exact hj rfl
      have zu : U (spot g i) j = 0 := zero _ _ (by
        have := j.property
        dsimp [spot]
        omega)
      simp [viewed, V, Matrix.mul_apply, Matrix.one_apply, ne, zu]

@[expose]
def shiftOne (g : α → Fin d) (A : Mat α) : Prop :=
  ShiftHomog (fun j => ((g j).val : ℤ)) (fun j => ((g j).val : ℤ)) 1 A

/-- Dilation for shifts of sufficiently small norm. -/
theorem dilation (g : α → Fin d) :
    ∃ r : ℝ, 0 < r ∧ ∀ A : Mat α, shiftOne g A → ‖A‖ ≤ r →
      ∃ S : Mat α, ‖S - 1‖ ≤ 1 ∧ Phase S ∧ Linked g (S ⊗ₖ stem d) A := by
  obtain ⟨r,hr,h⟩ := nhds_basis_closedBall.mem_iff.mp (completion g)
  refine ⟨r,hr, fun A sh hA => ?_⟩
  obtain ⟨S,b,p,e⟩ := h (show A ∈ closedBall 0 r by simpa using hA)
  exact ⟨S,b,p,links sh e⟩
