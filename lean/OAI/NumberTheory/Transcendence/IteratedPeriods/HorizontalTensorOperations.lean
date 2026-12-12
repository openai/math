module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.HorizontalComparisonMaps
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp

/-! # Connections for tensor operations -/

noncomputable section
open Matrix Filter Topology KaehlerDifferential
open scoped Kronecker

namespace OAI.NumberTheory.Transcendence.IteratedPeriods
variable {K A : Type*} [Field K] [Algebra K ℂ] [CommRing A] [Algebra K A]
  {T n m : Type*} [TopologicalSpace T] [Fintype n] [Fintype m]
  {x : T → AffineComplexPoint K A}
  {C : T → Matrix n n ℂ} {C' : T → Matrix m m ℂ}
  {ω : Matrix n n Ω[A⁄K]} {ω' : Matrix m m Ω[A⁄K]}

public lemma IsHorizontalOnDisks.const (c : Matrix n n ℂ) :
    IsHorizontalOnDisks x (fun _ => c) 0 := by
  intro γ _ _ _ i j
  have e : (0 : Matrix n n Ω[A⁄K]).map γ.contractDifferential = 0 := by
    ext i j
    exact map_zero γ.contractDifferential
  rw [e]
  simpa using hasDerivAt_const (0 : ℂ) (c i j)

public lemma IsHorizontalOnDisks.sum (h : IsHorizontalOnDisks x C ω) (h' : IsHorizontalOnDisks x C' ω') :
    IsHorizontalOnDisks x (fun t => fromBlocks (C t) 0 0 (C' t)) (fromBlocks ω 0 0 ω') := by
  intro γ t ht he i j
  have e : (fromBlocks ω 0 0 ω').map γ.contractDifferential =
      fromBlocks (ω.map γ.contractDifferential) 0 0 (ω'.map γ.contractDifferential) := by
    ext (_ | _) (_ | _) <;> simp <;> exact map_zero γ.contractDifferential
  rw [e, fromBlocks_multiply]
  simp only [Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  cases i <;> cases j
  · exact h γ t ht he _ _
  · simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · simpa using hasDerivAt_const (0 : ℂ) (0 : ℂ)
  · exact h' γ t ht he _ _

variable [DecidableEq n] [DecidableEq m]

@[expose] public def tensorConnection
    (ω : Matrix n n Ω[A⁄K]) (ω' : Matrix m m Ω[A⁄K]) :
    Matrix (n × m) (n × m) Ω[A⁄K] :=
  Matrix.of fun i j =>
    (if i.2 = j.2 then ω i.1 j.1 else 0) +
    (if i.1 = j.1 then ω' i.2 j.2 else 0)

public lemma IsHorizontalOnDisks.tens (h : IsHorizontalOnDisks x C ω) (h' : IsHorizontalOnDisks x C' ω') :
    IsHorizontalOnDisks x (fun t => C t ⊗ₖ C' t) (tensorConnection ω ω') := by
  rintro γ t ht he ⟨i,i'⟩ ⟨j,j'⟩
  have e : (tensorConnection ω ω').map γ.contractDifferential =
      ω.map γ.contractDifferential ⊗ₖ (1 : Matrix m m ℂ) +
      (1 : Matrix n n ℂ) ⊗ₖ ω'.map γ.contractDifferential := by
    ext ⟨a,a'⟩ ⟨b,b'⟩
    by_cases h : a = b <;> by_cases h' : a' = b' <;>
      simp [tensorConnection, h, h'] <;>
      first | exact map_zero γ.contractDifferential | exact map_add γ.contractDifferential _ _
  rw [e, Matrix.add_mul, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.one_mul, Matrix.add_apply, kronecker_apply, kronecker_apply,
    neg_add, ← neg_mul, ← mul_neg]
  exact (h γ t ht he i j).mul (h' γ t ht he i' j')

open scoped Matrix.Norms.Operator

omit [DecidableEq n] in
private lemma hasMatrixDerivAtZero_iff {f : ℂ → Matrix n n ℂ} {d} :
    HasMatrixDerivAtZero f d ↔ HasDerivAt f d 0 :=
  (hasDerivAt_pi.trans (forall_congr' fun _ => hasDerivAt_pi)).symm

public lemma IsHorizontalOnDisks.dual (g : T → (Matrix n n ℂ)ˣ)
    (h : IsHorizontalOnDisks x (fun t => (g t).val) ω) :
    IsHorizontalOnDisks x (fun t => ((g t)⁻¹).valᵀ) (-ωᵀ) := by
  intro γ t ht he i j
  have d := hasMatrixDerivAtZero_iff.mp (h.hasMatrixDerivAtZero γ t ht he)
  have di : HasDerivAt (fun z => (g (t z))⁻¹.val)
      (-((g (t 0))⁻¹.val * (-(ω.map γ.contractDifferential * (g (t 0)).val)) * (g (t 0))⁻¹.val)) 0 := by
    have h' := (hasFDerivAt_ringInverse (g (t 0))).comp_hasDerivAt 0 d
    simp only [Function.comp_def, Ring.inverse_unit] at h'
    exact h'
  rw [Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_assoc, Units.mul_inv,
    Matrix.mul_one, Matrix.mul_neg, neg_neg] at di
  have e : (-ωᵀ).map γ.contractDifferential = -(ω.map γ.contractDifferential)ᵀ := by
    ext i j
    exact map_neg γ.contractDifferential (ω j i)
  rw [e, Matrix.neg_mul, ← transpose_mul, Matrix.neg_apply, neg_neg]
  exact hasMatrixDerivAtZero_iff.mpr di j i

end OAI.NumberTheory.Transcendence.IteratedPeriods
