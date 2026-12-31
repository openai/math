module

public import Mathlib.LinearAlgebra.Eigenspace.Minpoly
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# A natural operation on jet dynamics

An endomorphism A with semisimple integral spectrum is exactly what we hope
to find. We want a defect operation in K[A] detecting failure and compatible
with shifting A by an integer. Use the nilpotent part at each integral
eigenvalue; elsewhere take identity.

For P7 weighted: this avoids Galois descent by working directly over ℚp.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open Module Module.End

variable {K V W : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]
  (A : End K V) (B : End K W)

lemma gen_compl (i : K) :
    IsCompl (A.maxGenEigenspace i) (⨅ n : ℕ, LinearMap.range ((A - i • 1)^n)) := by
  simp_rw [maxGenEigenspace, genEigenspace_top, genEigenspace_nat]
  exact LinearMap.isCompl_iSup_ker_pow_iInf_range_pow _

/-- Generalized eigenspace projector via Fitting decomposition. -/
def beam (i : K) : End K V :=
  Submodule.projection _ _ (gen_compl A i)

theorem beam_mem (i : K) (x : V) : beam A i x ∈ A.maxGenEigenspace i :=
  Submodule.projection_apply_mem _ _

theorem beam_natural (f : V →ₗ[K] W) (c : K)
    (h : ∀ x, B (f x) = f (A x) + c • f x)
    (i : K) (x : V) :
    beam B (i+c) (f x) = f (beam A i x) := by
  have step (n : ℕ) (x : V) :
      ((B - (i+c) • 1)^n) (f x) = f (((A - i • 1)^n) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [pow_succ', mul_apply, ih, LinearMap.sub_apply, LinearMap.smul_apply,
        one_apply, h, map_sub, map_smul]
      rw [add_smul]
      abel
  let y := beam A i x
  have h₁ : beam B (i+c) (f y) = f y := by
    apply Submodule.projection_apply_of_mem_left
    obtain ⟨n, hn⟩ := (mem_maxGenEigenspace A i y).mp (beam_mem A i x)
    exact (mem_maxGenEigenspace ..).mpr ⟨n, by rw [step, hn, map_zero]⟩
  suffices beam B (i+c) (f (x - y)) = 0 by
    rwa [map_sub, map_sub, h₁, sub_eq_zero] at this
  apply Submodule.projection_apply_of_mem_right
  rw [Submodule.mem_iInf]
  intro n
  obtain ⟨z,hz⟩ := (Submodule.mem_iInf _).mp (Submodule.sub_projection_mem (gen_compl A i) x) n
  exact ⟨f z, by rw [step, hz]; rfl⟩

theorem beam_commute (i : K) : Commute A (beam A i) := by
  ext x
  simpa only [mul_apply, add_zero] using (beam_natural A A A 0 (by simp) i x).symm

/-- A correction to the identity at the integer i. -/
def correction (i : ℤ) : End K V :=
  ((A - (i : K) • 1) - 1) * beam A i

variable [CharZero K]

lemma intEigen_finite : {i : ℤ | A.eigenspace i ≠ ⊥}.Finite :=
  A.finite_hasEigenvalue.preimage (Int.cast_injective (α := K)).injOn

lemma correction_support : Function.HasFiniteSupport (correction A) := by
  refine (intEigen_finite A).subset fun i hi =>
    hasEigenvalue_of_hasGenEigenvalue (k := A.maxGenEigenspaceIndex i) ?_
  change (A.genEigenspace i) _ ≠ ⊥
  rw [← maxGenEigenspace_eq]
  intro h
  apply hi
  have : beam A (i : K) = 0 := by
    ext x
    exact (Submodule.mem_bot K).mp (h ▸ beam_mem A i x)
  rw [correction, this, mul_zero]

/-- A defect operation natural also under integer shifts. -/
def fault : End K V :=
  1 + ∑ᶠ i, correction A i

omit [FiniteDimensional K W] in
lemma map_fault (x : V) (f : V →ₗ[K] W) :
    f (fault A x) = f x + ∑ᶠ i, f (correction A i x) := by
  let F : End K V →ₗ[K] W := f ∘ₗ LinearMap.applyₗ x
  change F (1 + ∑ᶠ i, correction A i) = _
  rw [map_add, map_finsum _ (correction_support A)]
  rfl

lemma fault_apply (x : V) :
    fault A x = x + ∑ᶠ i, correction A i x :=
  map_fault A x LinearMap.id

theorem fault_shift (f : V →ₗ[K] W) (c : ℤ)
    (h : ∀ x, B (f x) = f (A x) + (c : K) • f x)
    (x : V) :
    fault B (f x) = f (fault A x) := by
  rw [map_fault, fault_apply, add_right_inj, ← finsum_comp_equiv (Equiv.addRight c)]
  refine finsum_congr fun i => ?_
  change correction B (i+c) (f x) = _
  simp only [correction, mul_apply, Int.cast_add, beam_natural A B f c h, LinearMap.sub_apply,
    LinearMap.smul_apply, one_apply, h, map_sub, map_smul]
  rw [add_smul]
  abel

theorem fault_natural (f : V →ₗ[K] W) (h : ∀ x, B (f x) = f (A x)) (x : V) :
    fault B (f x) = f (fault A x) :=
  fault_shift A B f 0 (by simp [h]) x

theorem fault_gen (i : ℤ) {x} (hx : x ∈ A.maxGenEigenspace i) :
    fault A x = A x - (i : K) • x := by
  rw [fault_apply, finsum_eq_single _ i]
  · have : beam A i x = x := Submodule.projection_apply_of_mem_left _ hx
    rw [correction, mul_apply, this]
    exact add_sub_cancel ..
  · intro j hj
    have : beam A j x = 0 :=
      (Submodule.disjoint_def.mp (A.disjoint_genEigenspace (Int.cast_injective.ne hj) ⊤ ⊤))
        _ (beam_mem A j x) (mapsTo_maxGenEigenspace_of_comm (beam_commute A j) i hx)
    rw [correction, mul_apply, this, map_zero]

theorem fault_eigen (i : ℤ) {x} (hx : A x = (i : K) • x) : fault A x = 0 := by
  rw [fault_gen A i (eigenspace_le_maxGenEigenspace (mem_eigenspace_iff.mpr hx)), hx, sub_self]

theorem iSup_eigen_of_fault (h : fault A = 0) : (⨆ i : ℤ, A.eigenspace i) = ⊤ := by
  have beamEigen (i : ℤ) (x : V) : A (beam A i x) = (i : K) • beam A i x := by
    rw [← sub_eq_zero, ← fault_gen A i (beam_mem A i x), h]; rfl
  let U := ⨆ i : ℤ, A.eigenspace i
  refine top_unique fun x _ => ?_
  have corr (i : ℤ) : U.mkQ (correction A i x) = 0 := by
    let y := beam A i x
    change U.mkQ (A y - (i : K) • y - y) = 0
    rw [beamEigen, sub_self, zero_sub, map_neg, neg_eq_zero]
    exact (Submodule.Quotient.mk_eq_zero U).mpr
      (le_iSup (fun j : ℤ => A.eigenspace j) i <|
        mem_eigenspace_iff.mpr (beamEigen i x))
  apply (Submodule.Quotient.mk_eq_zero U).mp
  change U.mkQ x = 0
  simpa only [h, LinearMap.zero_apply, map_zero, corr, finsum_zero, add_zero]
    using (map_fault A x U.mkQ).symm

open Polynomial

/-- Naturality implies the operation is polynomial on A: apply it to
1 in the regular module K[A]. -/
theorem fault_poly : ∃ f : K[X], aeval A f = fault A := by
  let R := (aeval (R := K) A).range
  let a : R := ⟨A, X, aeval_X A⟩
  let M : End K R := LinearMap.mulLeft K a
  let y := fault M 1
  have : fault A = y.val := by
    ext x
    let ev := LinearMap.applyₗ x ∘ₗ R.val.toLinearMap
    exact fault_natural M A ev (fun _ => rfl) 1
  rw [this]
  exact y.property

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
