module

public import OAI.NumberTheory.Transcendence.Curves.Integrals.Holonomy
public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsBasis
public import OAI.NumberTheory.Transcendence.MixedTate.TMatrix.Defs
import OAI.NumberTheory.Transcendence.Curves.Punctured

/-!
# Comparison matrices for paths on a punctured line

Take finitely many distinct punctures, with one form `dz/(z-p)` per
puncture. We define an ordinary (non-tangential) comparison matrix in
this de Rham basis by prescribing the rational structure its columns
span, the rational span of path holonomies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves
open Analytic Set

variable {α : Type} (p : α ↪ ℂ)

/-- Domain of the line punctured at the image of `p`. -/
def poleDomain : Set ℂ := (Set.range p)ᶜ

theorem mem_poleDomain (z : ℂ) :
    z ∈ poleDomain p ↔ ∀ a, z ≠ p a := by
  simp [poleDomain, eq_comm]

theorem ne_pole (z : poleDomain p) (a) : (z : ℂ) ≠ p a :=
  (mem_poleDomain ..).mp z.prop a

theorem poleDomain_open [Finite α] : IsOpen (poleDomain p) :=
  (Set.finite_range _).isClosed.isOpen_compl

instance [Finite α] : IsAnalyticCurve (poleDomain p) :=
  .of_isOpen (poleDomain_open p)

instance [Finite α] : PathConnectedSpace (poleDomain p) := by
  let S := (Set.finite_range p).toFinset
  have : poleDomain p = U S := by simp [poleDomain, U, S]
  rw [this]
  infer_instance

/-- The alphabet `dz/(z-p)`. -/
def poleForm (a : α) : OneForm (poleDomain p) :=
  OneForm.ofFun (fun z => ((z : ℂ) - p a)⁻¹) Subtype.val
    (fun _ => (regAt_subtype_val.sub regAt_const).inv (sub_ne_zero.mpr (ne_pole _ _ _)))
    (fun _ => regAt_subtype_val)

theorem poleForm_eval (a : α) {f : ℂ → poleDomain p} {z}
    (hf : HolAt f z) :
    (poleForm p a).eval f z =
      deriv (fun t => (f t : ℂ)) z / ((f z : ℂ) - p a) := by
  rw [poleForm, OneForm.ofFun, OneForm.mul_eval, OneForm.d_eval _ _ hf,
    div_eq_inv_mul]
  rfl

/-- Punctured-line path holonomy. -/
abbrev poleHolonomy {x y : poleDomain p} (b : Bound) (γ : πpath x y) : Series ℂ α b :=
  holonomy b (poleForm p) γ

/-- Rational structure in de Rham path space. -/
def ordinaryRat (x y : poleDomain p) (n : ℕ) : Submodule ℚ (TWords ℂ α n) :=
  Submodule.span ℚ (Set.range (fun γ : πpath x y => poleHolonomy p (.fin n) γ))

theorem poleHolonomy_mem {x y : poleDomain p} (n : ℕ) (γ : πpath x y) :
    poleHolonomy p (.fin n) γ ∈ ordinaryRat p x y n :=
  Submodule.subset_span ⟨γ, rfl⟩

section

open MixedTate Matrix

variable [DecidableEq α] [Finite α] {n : ℕ}

/-- Column viewed as a word vector. -/
def wordColumn (P : TMatrix (Word α n)) (j : Word α n) : TWords ℂ α n :=
  ⟨fun w => P.P w j⟩

theorem wordColumn_coeff (P : TMatrix (Word α n)) (j w : Word α n) :
    wordColumn P j w = P.P w j :=
  (Series.coeff_eq _ w).symm

/-- Condition on a comparison matrix in terms of its degrees and columns. -/
structure IsWordMatrix (V : Submodule ℚ (TWords ℂ α n)) (P : TMatrix (Word α n)) : Prop where
  deg (w : Word α n) : P.deg w = w.val.length
  span : Submodule.span ℚ (Set.range (wordColumn P)) = V

/-- Comparison matrix condition for ordinary paths. -/
abbrev IsPathMatrix (x y : poleDomain p) (n : ℕ) (P : TMatrix (Word α n)) : Prop :=
  IsWordMatrix (ordinaryRat p x y n) P

namespace IsWordMatrix

variable {V : Submodule ℚ (TWords ℂ α n)} {P : TMatrix (Word α n)}

theorem column_mem (h : IsWordMatrix V P) (i) : wordColumn P i ∈ V :=
  h.span ▸ Submodule.subset_span ⟨i, rfl⟩

theorem coeff_sum (P : TMatrix (Word α n)) (c : Word α n → ℚ) :
    (∑ i, c i • wordColumn P i).coeff =
      P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  funext w
  rw [Series.coeff_eq]
  simp only [Series.sum_apply, Series.smul_apply, wordColumn_coeff,
    Matrix.mulVec, dotProduct, Rat.smul_def, mul_comm]

theorem mem_iff (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∃ c : Word α n → ℚ, v.coeff = P.P.val *ᵥ (fun i => (c i : ℂ)) := by
  rw [← h.span, Submodule.mem_span_range_iff_exists_fun]
  apply exists_congr
  intro c
  rw [← coeff_sum, Series.coeff_injective.eq_iff, eq_comm]

theorem mem_iff' (h : IsWordMatrix V P) (v : TWords ℂ α n) :
    v ∈ V ↔ ∀ i, ((P.P⁻¹).val *ᵥ v.coeff) i ∈ Set.range (fun c : ℚ => (c : ℂ)) := by
  rw [h.mem_iff]
  constructor
  · rintro ⟨c, e⟩ i
    rw [e, mulVec_mulVec, Units.inv_mul, one_mulVec]
    exact ⟨_, rfl⟩
  · intro h
    choose c hc using h
    refine ⟨c, ?_⟩
    rw [funext hc, mulVec_mulVec, Units.mul_inv, one_mulVec]

end IsWordMatrix
end

end OAI.NumberTheory.Transcendence.Curves
