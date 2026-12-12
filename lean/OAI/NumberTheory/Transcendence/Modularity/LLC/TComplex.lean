module

public import OAI.NumberTheory.Transcendence.Modularity.CScalar
public import OAI.NumberTheory.Transcendence.Deep.ATower.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Complex coefficients for adic towers

`ATower.CX` is extension of scalars from ℤp via `Modularity.ιp`.
Morphism maps `Hom.cx`. Use
`open scoped OAI.NumberTheory.Transcendence.Modularity.CScalar` for the scalar instances.

The elementary API follows ATower.Rat. We also give coefficient
extraction lemmas (`exists_cx`, `sum_smul_toCX_eq_zero`):
a complex class is a finite sum of integral adic classes with
linearly independent complex coefficients, and if no torsion
then vanishing of such a sum implies vanishing termwise.
Helpful for e.g. descent of invariants.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep.ATower

open scoped TensorProduct OAI.NumberTheory.Transcendence.Modularity.CScalar

variable {p : ℕ} [Fact p.Prime]
variable (A : ATower p)

abbrev CX := ℂ ⊗[ℤ_[p]] A.Lim

def toCX : A.Lim →ₗ[ℤ_[p]] A.CX :=
  TensorProduct.mk _ _ _ (1 : ℂ)

lemma smul_toCX (c : ℂ) (x : A.Lim) :
    c • A.toCX x = c ⊗ₜ x := by simp [toCX, TensorProduct.smul_tmul']

lemma exists_cx (x : A.CX) :
    ∃ (n : ℕ) (c : Fin n → ℂ) (v : Fin n → A.Lim),
      LinearIndependent ℤ_[p] c ∧ x = ∑ i, c i • A.toCX (v i) := by
  obtain ⟨k,r,y,rfl⟩ := TensorProduct.exists_sum_tmul_eq x
  let P := Submodule.span ℤ_[p] (Set.range r)
  have : Module.Finite ℤ_[p] P := Module.Finite.span_of_finite _ (Set.finite_range r)
  let b := Module.finBasis ℤ_[p] P
  let z (j : Fin k) : P := ⟨r j, Submodule.subset_span ⟨j,rfl⟩⟩
  refine ⟨_, P.subtype ∘ b, fun i => ∑ j, b.repr (z j) i • y j,
    b.linearIndependent.map' _ (by simp), ?_⟩
  simp only [smul_toCX, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul,
    Function.comp_apply, ← map_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← TensorProduct.sum_tmul, ← map_sum, b.sum_repr]
  rfl

lemma sum_smul_toCX_eq_zero [Module.IsTorsionFree ℤ_[p] A.Lim]
    {ι : Type*} [Fintype ι] {c : ι → ℂ} (hc : LinearIndependent ℤ_[p] c)
    (v : ι → A.Lim) (h : ∑ i, c i • A.toCX (v i) = 0) (i : ι) :
    v i = 0 := by
  let P := Submodule.span ℤ_[p] (Set.range c)
  let b := Module.Basis.span hc
  have he : ∑ i, b i ⊗ₜ[ℤ_[p]] v i = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap P.subtype P.subtype_injective
    simp only [map_sum, LinearMap.rTensor_tmul, map_zero]
    simpa [P, b, smul_toCX] using h
  replace he := TensorProduct.sum_tmul_basis_left_eq_zero b (Finsupp.equivFunOnFinite.symm v)
    (by simpa [Finsupp.sum_fintype] using he)
  exact DFunLike.congr_fun he i

lemma toCX_injective [Module.IsTorsionFree ℤ_[p] A.Lim] : Function.Injective A.toCX := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have h : LinearIndependent ℤ_[p] (fun _ : Unit => (1 : ℂ)) :=
    linearIndependent_unique_iff.mpr one_ne_zero
  exact A.sum_smul_toCX_eq_zero h (fun _ => v) (by simp [hv]) ()

namespace Hom

variable {A} {B : ATower p} {C : ATower p}

-- Adaptation of the parallel API for `rat` in Deep.ATower.Rat.
def cx (f : A.Hom B) : A.CX →ₗ[ℂ] B.CX :=
  f.lim.baseChange _

@[simp] lemma cx_tmul (f : A.Hom B) (q : ℂ) (x : A.Lim) :
    f.cx (q ⊗ₜ x) = q ⊗ₜ f.lim x :=
  LinearMap.baseChange_tmul ..

@[simp] lemma cx_toCX (f : A.Hom B) (x : A.Lim) :
    f.cx (A.toCX x) = B.toCX (f.lim x) :=
  f.cx_tmul 1 x

@[simp] lemma id_cx : (id A).cx = LinearMap.id := by simp [cx]

@[simp] lemma comp_cx (g : B.Hom C) (f : A.Hom B) :
    (g.comp f).cx = g.cx ∘ₗ f.cx := by simp [cx, LinearMap.baseChange_comp]

def cxLinear : A.Hom B →ₗ[ℤ_[p]] A.CX →ₗ[ℂ] B.CX :=
  LinearMap.baseChangeHom .. ∘ₗ limLinear

@[simp] lemma cxLinear_apply (f : A.Hom B) : cxLinear f = f.cx := rfl

@[simp] lemma zero_cx :
    (0 : A.Hom B).cx = 0 :=
  map_zero (cxLinear (A := A) (B := B))
@[simp] lemma neg_cx (f : A.Hom B) :
    (-f).cx = -f.cx :=
  map_neg (cxLinear (A := A) (B := B)) ..
@[simp] lemma add_cx (f g : A.Hom B) :
    (f+g).cx = f.cx + g.cx :=
  map_add (cxLinear (A := A) (B := B)) ..
@[simp] lemma sub_cx (f g : A.Hom B) :
    (f-g).cx = f.cx - g.cx :=
  map_sub (cxLinear (A := A) (B := B)) ..
@[simp] lemma nsmul_cx (k : ℕ) (f : A.Hom B) :
    (k • f).cx = k • f.cx :=
  map_nsmul (cxLinear (A := A) (B := B)) ..
@[simp] lemma zsmul_cx (k : ℤ) (f : A.Hom B) :
    (k • f).cx = k • f.cx :=
  map_zsmul (cxLinear (A := A) (B := B)) ..
@[simp] lemma smul_cx (k : ℤ_[p]) (f : A.Hom B) :
    (k • f).cx = k • f.cx :=
  map_smul (cxLinear (A := A) (B := B)) ..

lemma cx_injective (f : A.Hom B) (hf : ∀ n, Function.Injective (f.f n)) :
    Function.Injective f.cx :=
  Module.Flat.lTensor_preserves_injective_linearMap _ (f.lim_injective hf)

lemma cx_surjective [∀ n, Finite (A n)] (f : A.Hom B)
    (hf : ∀ n, Function.Surjective (f.f n)) :
    Function.Surjective f.cx :=
  LinearMap.baseChange_surjective _ (f.lim_surjective hf)

lemma cx_bijective (f : A.Hom B) (hf : ∀ n, Function.Bijective (f.f n)) :
    Function.Bijective f.cx :=
  ⟨f.cx_injective (fun n => (hf n).1),
   LinearMap.baseChange_surjective _ (f.lim_bijective hf).2⟩

lemma cx_exact [∀ n, Finite (A n)]
    (f : A.Hom B) (g : B.Hom C)
    (h : ∀ n, Function.Exact (f.f n) (g.f n)) :
    Function.Exact f.cx g.cx :=
  Module.Flat.lTensor_exact ℂ (lim_exact f g h)

def cxEquiv (f : A.Hom B) (hf : ∀ n, Function.Bijective (f.f n)) :
    A.CX ≃ₗ[ℂ] B.CX :=
  LinearEquiv.ofBijective f.cx (f.cx_bijective hf)

@[simp] lemma cxEquiv_apply (f : A.Hom B) (hf) (x : A.CX) :
    f.cxEquiv hf x = f.cx x := rfl


lemma cx_exact_of_kerSurj (f : A.Hom B) (g : B.Hom C)
    (h : ∀ n, Function.Exact (f.f n) (g.f n)) (hf : f.KerSurj) :
    Function.Exact f.cx g.cx :=
  Module.Flat.lTensor_exact ℂ (lim_exact_of_kerSurj f g h hf)

@[simp] lemma sum_cx {ι : Type*} (s : Finset ι) (f : ι → A.Hom B) :
    (∑ i ∈ s, f i).cx = ∑ i ∈ s, (f i).cx :=
  map_sum cxLinear f s

end Hom

section Pi

variable {ι : Type*} [Finite ι] (V : ι → ATower p)

lemma cxEval_bijective :
    Function.Bijective (LinearMap.pi fun i => (eval V i).cx) := by
  classical
  let := Fintype.ofFinite ι
  let e : (pi V).CX ≃ₗ[ℂ] (∀ i, (V i).CX) :=
    (LinearEquiv.baseChange _ _ _ _ (piLim V)).trans (TensorProduct.piRight ..)
  suffices (LinearMap.pi fun i => (eval V i).cx) = e.toLinearMap by rw [this]; exact e.bijective
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add _ _ hi hj => rw [map_add, map_add, hi, hj]
  | tmul a x =>
    funext i
    simp [e]

def piCX : (pi V).CX ≃ₗ[ℂ] (∀ i, (V i).CX) :=
  LinearEquiv.ofBijective _ (cxEval_bijective V)

@[simp] lemma piCX_apply (x : (pi V).CX) (i : ι) :
    piCX V x i = (eval V i).cx x := rfl

@[simp] lemma cxEval_piCX_symm (x : ∀ i, (V i).CX) (i : ι) :
    (eval V i).cx ((piCX V).symm x) = x i :=
  congrFun ((piCX V).apply_symm_apply x) i

end Pi

variable (p)

def baseCX : (base p).CX ≃ₗ[ℂ] ℂ :=
  (LinearEquiv.baseChange _ _ _ _
    (LinearEquiv.ofBijective _ (baseLift_bijective p)).symm).trans
  (TensorProduct.AlgebraTensorModule.rid ..)

@[simp] lemma baseCX_toCX (x : ℤ_[p]) :
    baseCX p ((base p).toCX (baseLift p x)) = algebraMap _ _ x := by
  let e := LinearEquiv.ofBijective _ (baseLift_bijective p)
  change baseCX p (1 ⊗ₜ e x) = _
  rw [baseCX, LinearEquiv.trans_apply, LinearEquiv.baseChange_tmul, e.symm_apply_apply,
    TensorProduct.AlgebraTensorModule.rid_tmul, Algebra.smul_def, mul_one]

@[simp] lemma baseCX_symm (x : ℂ) : (baseCX p).symm x = x ⊗ₜ baseLift p 1 := by
  rw [← smul_toCX]
  apply (baseCX p).injective
  simp

variable {p}

lemma small_cx [∀ n, Small.{0} (A n)] : Small.{0} A.CX := by
  have : Small.{0} A.Lim := small_of_injective Lim.val_injective
  infer_instance

end OAI.NumberTheory.Transcendence.Deep.ATower
