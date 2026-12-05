module

public import Mathlib.Analysis.Quaternion
public import Mathlib.LinearAlgebra.Trace

namespace OAI

/-! Some elementary real trace identities for the coefficient computation. -/

namespace Yamabe.Index.Character

open Module (End)
open scoped BigOperators TensorProduct Quaternion

local notation "tr" => LinearMap.trace ℝ _

variable {M N : Type*} [AddCommGroup M] [Module ℝ M] [AddCommGroup N] [Module ℝ N]

public lemma tr_eq (f : End ℝ M) (g : End ℝ N) (e : M ≃ₗ[ℝ] N)
    (h : ∀ x, e (f x) = g (e x)) : tr f = tr g := by
  rw [← LinearMap.trace_conj' f e]
  congr 1
  ext x
  change e (f (e.symm x)) = _
  rw [h, e.apply_symm_apply]

public lemma tr_prod {P : Type*} [AddCommGroup P] [Module ℝ P]
    [Module.Finite ℝ M] [Module.Finite ℝ N]
    (f : End ℝ P) (g : End ℝ M) (h : End ℝ N) (e : P ≃ₗ[ℝ] M × N)
    (hf : ∀ x, e (f x) = (g (e x).1, h (e x).2)) : tr f = tr g + tr h :=
  (tr_eq f (g.prodMap h) e hf).trans (LinearMap.trace_prodMap' _ _)

public lemma tr_hom {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [Module.Finite ℝ E] [Module.Finite ℝ F]
    (h : End ℝ (E →L[ℝ] F)) (f : End ℝ E) (g : End ℝ F)
    (hh : ∀ ℓ x, h ℓ x = g (ℓ (f x))) : tr h = tr f * tr g := by
  rw [← LinearMap.trace_transpose' f, ← LinearMap.trace_tensorProduct']
  symm
  let e := (dualTensorHomEquiv ℝ E F).trans LinearMap.toContinuousLinearMap
  have he (x : Module.Dual ℝ E) (y : F) (z : E) :
      e (x ⊗ₜ[ℝ] y) z = x z • y := dualTensorHom_apply ..
  refine tr_eq (M := Module.Dual ℝ E ⊗[ℝ] F) (TensorProduct.map (Module.Dual.transpose f) g) h e ?_
  intro t
  induction t using TensorProduct.inductionOn with
  | tmul x y =>
    ext z
    rw [hh, he, TensorProduct.map_tmul, he, map_smul]
    rfl
  | add a b ha hb => simp only [map_add, ha, hb]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

public lemma tr_pi [Module.Finite ℝ M] (f : End ℝ (ι → M)) :
    tr f = ∑ i, tr (LinearMap.proj i ∘ₗ f ∘ₗ LinearMap.single ℝ (fun _ => M) i) := by
  have hf : f = ∑ i : ι, (f ∘ₗ LinearMap.single ℝ (fun _ => M) i) ∘ₗ LinearMap.proj i := by
    apply LinearMap.ext
    intro x
    rw [LinearMap.sum_apply]
    change _ = ∑ i : ι, f (Pi.single i (x i))
    rw [← map_sum, Finset.univ_sum_single]
  conv_lhs => rw [hf, map_sum]
  exact Finset.sum_congr rfl fun _ _ => LinearMap.trace_comp_comm' _ _

public lemma tr_complex (f : End ℝ M) (e : M ≃ₗ[ℝ] (ι → ℂ)) (a : ι → ℂ)
    (h : ∀ i z, e (f (e.symm (Pi.single i z))) i = a i * z) :
    tr f = 2 * (∑ i, a i).re := by
  have h' (g : End ℝ ℂ) (w : ℂ) (hg : ∀ z, g z = w * z) : tr g = 2 * w.re := by
    rw [LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI]
    simp [Matrix.trace, Fin.sum_univ_two, LinearMap.toMatrix_apply, hg, two_mul]
  rw [← LinearMap.trace_conj' f e, tr_pi, Complex.re_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => h' _ _ (h i)

private lemma tracial (t : ℍ[ℝ] →ₗ[ℝ] ℝ) (tc : ∀ a b, t (a*b) = t (b*a)) (q : ℍ[ℝ]) :
    t q = q.re * t 1 := by
  let i : ℍ[ℝ] := ⟨0,1,0,0⟩
  let j : ℍ[ℝ] := ⟨0,0,1,0⟩
  let a : ℍ[ℝ] := ⟨0, 0, q.imK/2, -q.imJ/2⟩
  let b : ℍ[ℝ] := ⟨0, 0, 0, q.imI/2⟩
  have h : q = q.re • 1 + (i*a-a*i) + (j*b-b*j) := by
    ext <;> simp [i,j,a,b]
    ring
  conv_lhs => rw [h]
  rw [map_add, map_add, map_smul, map_sub, map_sub, tc i, tc j]
  simp

public lemma tr_factor (ρ : ℍ[ℝ] →ₐ[ℝ] End ℝ M) (f : End ℝ M)
    (hf : ∀ q x, f (ρ q x) = ρ q (f x)) (q : ℍ[ℝ]) :
    tr (ρ q * f) = q.re * tr f := by
  let t := tr ∘ₗ LinearMap.mulRight ℝ f ∘ₗ ρ.toLinearMap
  have tc (a b) : t (a*b) = t (b*a) := by
    have comm : f * ρ a = ρ a * f := LinearMap.ext (hf a)
    change tr (ρ (a*b) * f) = tr (ρ (b*a) * f)
    rw [map_mul ρ, map_mul ρ, mul_assoc, LinearMap.trace_mul_comm, mul_assoc, comm, mul_assoc]
  change t q = _
  rw [tracial t tc]
  change q.re * tr (ρ 1 * f) = _
  rw [map_one, one_mul]

private lemma tr_mulRight (q : ℍ[ℝ]) : tr (LinearMap.mulRight ℝ q) = q.re * 4 := by
  let R := (LinearMap.mul ℝ ℍ[ℝ]).flip
  have Rm (a b) : R (a*b) = R b * R a := LinearMap.ext fun x => (mul_assoc x a b).symm
  have tc (a b) : tr (R (a*b)) = tr (R (b*a)) := by rw [Rm,Rm,LinearMap.trace_mul_comm]
  have h : tr (R q) = q.re * tr (R 1) := tracial (tr ∘ₗ R) tc q
  change tr (R q) = _
  have R1 : R 1 = 1 := LinearMap.ext fun x => mul_one x
  rw [h, R1, LinearMap.trace_one]
  norm_num [Quaternion.finrank_eq_four]

public lemma tr_quat (f : End ℝ ℍ) (a b : ℍ)
    (hf : ∀ q, f q = a * q * b) : tr f = (2*a.re) * (2*b.re) := by
  have h : f = Algebra.lmul ℝ ℍ a * LinearMap.mulRight ℝ b :=
    LinearMap.ext fun q => (hf q).trans (mul_assoc a q b)
  rw [h, tr_factor _ _ (fun x y => mul_assoc x y b), tr_mulRight]
  ring

end Yamabe.Index.Character

end OAI
