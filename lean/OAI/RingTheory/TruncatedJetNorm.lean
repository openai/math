module

public import OAI.RingTheory.TruncatedJet
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Algebra.Exponential

import OAI.NumberTheory.Transcendence.Shared.Grid.Matrix
import OAI.NumberTheory.Transcendence.Shared.PolyAction.Bounds

/-!
# The coefficient norm of a truncated jet

The sum of the norms of the coefficients defines a ring norm. It bounds the
effects of truncation, renaming variables, and the exponential on nilpotent
jets.
-/

@[expose] public noncomputable section

open OAI.NumberTheory.Transcendence

namespace OAI.RingTheory

open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {ι κ : Type*} [Finite ι] [Finite κ] {r : ℕ}
variable {R : Type*} [NormedCommRing R]

namespace JetNorm

open PolyAction

private theorem norm_repr_mk_le (p : MvPolynomial ι R) :
    ‖Jet.repr (Jet.mk r p)‖ ≤ ‖p‖ := by
  rw [Jet.repr, LinearMap.comp_apply, norm_fromCoeffs, Jet.vec_mk]
  exact sum_norm_coeffVec_le _ _

def ringNorm : RingNorm (Jet ι r R) where
  toFun z := ‖Jet.repr z‖
  map_zero' := by simp
  add_le' z w := by rw [map_add]; apply norm_add_le
  neg' _ := by simp
  eq_zero_of_map_eq_zero' z hz := by
    rw [← Jet.mk_repr z, norm_eq_zero.mp hz, map_zero]
  mul_le' z w := by
    have := (norm_repr_mk_le (r := r) (Jet.repr z * Jet.repr w)).trans (norm_mul_le ..)
    rwa [map_mul, Jet.mk_repr, Jet.mk_repr] at this

scoped instance : NormedCommRing (Jet ι r R) where
  __ := (inferInstance : CommRing (Jet ι r R))
  __ := ringNorm.toNormedRing

end JetNorm

open scoped JetNorm

namespace Jet

theorem norm_repr (z : Jet ι r R) : ‖repr z‖ = ‖z‖ := rfl

theorem norm_mk_le (r : ℕ) (p : MvPolynomial ι R) : ‖mk r p‖ ≤ ‖p‖ :=
  JetNorm.norm_repr_mk_le p

theorem norm_eq_sum (z : Jet ι r R) :
    ‖z‖ = ∑ d : PolyAction.Mon ι r, ‖coeff d.val z‖ :=
  PolyAction.norm_fromCoeffs (vec z)

theorem norm_coeff_le (d : ι →₀ ℕ) (z : Jet ι r R) : ‖coeff d z‖ ≤ ‖z‖ := by
  rw [← coeff_repr, ← norm_repr]
  exact MvPolynomial.norm_coeff_le ..

theorem norm_constant_le (z : Jet ι r R) : ‖constant z‖ ≤ ‖z‖ := by
  rw [← coeff_zero]
  exact norm_coeff_le ..

theorem norm_trunc_le {s : ℕ} (h : s ≤ r) (z : Jet ι r R) : ‖trunc h z‖ ≤ ‖z‖ := by
  nth_rw 1 [← mk_repr z]
  rw [trunc_mk]
  exact (norm_mk_le ..).trans_eq (norm_repr z)

theorem norm_rename_le (f : ι → κ) (z : Jet ι r R) : ‖rename f z‖ ≤ ‖z‖ := by
  nth_rw 1 [← mk_repr z]
  rw [rename_mk]
  exact ((norm_mk_le ..).trans (MvPolynomial.norm_rename_le ..)).trans_eq (norm_repr z)

theorem norm_X_le [NormOneClass R] (r : ℕ) (i : ι) :
    ‖(X r i : Jet ι r R)‖ ≤ 1 := by
  rw [← mk_X]
  exact (norm_mk_le ..).trans_eq (MvPolynomial.norm_X _)

theorem norm_algebraMap (c : R) :
    ‖algebraMap R (Jet ι r R) c‖ = ‖c‖ := by
  apply le_antisymm
  · rw [← mk_C]
    exact (norm_mk_le ..).trans_eq (MvPolynomial.norm_C _)
  · simpa using norm_constant_le (algebraMap R (Jet ι r R) c)

end Jet

namespace JetNorm

scoped instance [NormOneClass R] : NormOneClass (Jet ι r R) :=
  ⟨by rw [← map_one (algebraMap R _), Jet.norm_algebraMap, norm_one]⟩

scoped instance {A : Type*} [SeminormedCommRing A] [Algebra A R] [IsBoundedSMul A R] :
    IsBoundedSMul A (Jet ι r R) :=
  .of_norm_smul_le fun c z => by
    rw [← Jet.norm_repr, ← Jet.norm_repr z, LinearMap.map_smul_of_tower]
    exact norm_smul_le ..

scoped instance {K : Type*} [NormedField K] [NormedAlgebra K R] :
    NormedAlgebra K (Jet ι r R) where
  norm_smul_le := norm_smul_le

scoped instance {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] :
    CompleteSpace (Jet ι r K) :=
  FiniteDimensional.complete K _

end JetNorm

/-! ## Exponentials -/

namespace Jet

theorem nilpotent_exp_eq_exp {A : Type*} [TopologicalSpace A] [Ring A] [IsTopologicalRing A]
    [Algebra ℚ A] {x : A} (hx : IsNilpotent x) :
    IsNilpotent.exp x = NormedSpace.exp x := by
  obtain ⟨n, hn⟩ := hx
  rw [Grid.exp_of_pow_zero ℚ hn, IsNilpotent.exp_eq_sum hn]

theorem norm_nilpotent_exp_le {A : Type*} [NormedRing A] [NormOneClass A] [NormedAlgebra ℚ A]
    {x : A} (hx : IsNilpotent x) :
    ‖IsNilpotent.exp x‖ ≤ Real.exp ‖x‖ := by
  obtain ⟨n, hn⟩ := hx
  rw [IsNilpotent.exp_eq_sum hn]
  refine ((norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => ?_)).trans
    (Real.sum_le_exp_of_nonneg (norm_nonneg x) n)
  rw [norm_smul, norm_inv, show ∀ q : ℚ, ‖q‖ = |(q : ℝ)| from fun _ => rfl,
    Rat.cast_natCast, abs_of_nonneg (by positivity), div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_pow_le ..) (by positivity)

theorem expCoordinate_eq_smul_exp [Algebra ℚ R] (r : ℕ) (τ : R) (x : ι → R) (i : ι) :
    expCoordinate r τ x i = x i • NormedSpace.exp (τ • X r i) := by
  rw [expCoordinate, nilpotent_exp_eq_exp (isNilpotent (by simp))]

theorem norm_expCoordinate_le [NormedAlgebra ℚ R] [NormOneClass R]
    (r : ℕ) (τ : R) (x : ι → R) (i : ι) :
    ‖expCoordinate r τ x i‖ ≤ ‖x i‖ * Real.exp ‖τ‖ := by
  let v : Jet ι r R := τ • X r i
  have hv : IsNilpotent v := isNilpotent (by simp [v])
  rw [expCoordinate]
  refine (norm_smul_le (x i) (IsNilpotent.exp v)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  refine (norm_nilpotent_exp_le hv).trans (Real.exp_le_exp.mpr ?_)
  exact (norm_smul_le τ _).trans (mul_le_of_le_one_right (norm_nonneg _) (norm_X_le ..))

end Jet
end OAI.RingTheory
