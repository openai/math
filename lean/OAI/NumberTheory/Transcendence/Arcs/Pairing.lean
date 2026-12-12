module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Real structures and alternating pairings for relative periods

* Vectors, matrices and spaces over ℂ, standard real structure.
* Conjugation `star` on vectors, `barM` on matrices; `vx`, `vy` real and imaginary
  parts of vectors (still complex).
* `Pairing`: real skew-symmetric matrix ω.
* `ω.area p`: area Ω(Re p, Im p).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix
open Complex (I)
open scoped ComplexConjugate Matrix.Norms.Elementwise

variable {ι κ σ : Type*}

/-- Entrywise conjugation. -/
def barM (A : Matrix ι κ ℂ) : Matrix ι κ ℂ := A.map conj

@[simp] lemma barM_apply (A : Matrix ι κ ℂ) (i j) : barM A i j = conj (A i j) := rfl

@[simp] lemma barM_barM (A : Matrix ι κ ℂ) : barM (barM A) = A := by ext; simp

@[simp] lemma barM_transpose (A : Matrix ι κ ℂ) : barM Aᵀ = (barM A)ᵀ := rfl

lemma barM_eq (A : Matrix ι κ ℂ) : barM A = (Aᴴ)ᵀ := rfl

@[simp] lemma barM_zero : barM (0 : Matrix ι κ ℂ) = 0 := by ext; simp
@[simp] lemma barM_add (A B : Matrix ι κ ℂ) : barM (A+B) = barM A + barM B := by ext; simp
@[simp] lemma barM_neg (A : Matrix ι κ ℂ) : barM (-A) = -barM A := by ext; simp
@[simp] lemma barM_sub (A B : Matrix ι κ ℂ) : barM (A-B) = barM A - barM B := by ext; simp

@[simp] lemma barM_smul (c : ℂ) (A : Matrix ι κ ℂ) :
    barM (c • A) = conj c • barM A := by ext; simp
@[simp] lemma barM_real_smul (r : ℝ) (A : Matrix ι κ ℂ) :
    barM (r • A) = r • barM A := by ext; simp [Complex.real_smul]

@[simp] lemma barM_one [DecidableEq ι] : barM (1 : Matrix ι ι ℂ) = 1 := by
  rw [barM_eq, conjTranspose_one, transpose_one]

@[simp] lemma barM_mul [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ σ ℂ) :
    barM (A*B) = barM A * barM B := Matrix.map_mul

@[simp] lemma barM_inv [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    barM A⁻¹ = (barM A)⁻¹ := by
  rw [barM_eq, barM_eq, conjTranspose_nonsing_inv, transpose_nonsing_inv]

lemma star_mv [Fintype κ] (A : Matrix ι κ ℂ) (x) :
    star (A *ᵥ x) = barM A *ᵥ star x := by rw [barM_eq, mulVec_transpose, star_mulVec]

lemma conj_dot [Fintype ι] (x y : ι → ℂ) :
    conj (x ⬝ᵥ y) = star x ⬝ᵥ star y := by simp [dotProduct]

@[simp] lemma norm_barM [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) :
    ‖barM A‖ = ‖A‖ := by rw [barM_eq, norm_transpose, norm_conjTranspose]

@[fun_prop] lemma continuous_barM : Continuous (barM (ι:=ι) (κ:=κ)) := by
  rw [show barM = fun A : Matrix ι κ ℂ => Aᴴᵀ from funext barM_eq]
  fun_prop

/-- Conjugate submodule. -/
def barV (V : Submodule ℂ (ι → ℂ)) : Submodule ℂ (ι → ℂ) where
  carrier := {x | star x ∈ V}
  add_mem' := by simp; exact V.add_mem
  zero_mem' := by simp
  smul_mem' := by simp; exact fun _ _ => V.smul_mem _

lemma mem_barV {V : Submodule ℂ (ι → ℂ)} {x} : x ∈ barV V ↔ star x ∈ V := Iff.rfl

@[simp] lemma star_mem_barV {V : Submodule ℂ (ι → ℂ)} {x} :
    star x ∈ barV V ↔ x ∈ V := by simp [mem_barV]

@[simp] lemma barV_barV (V : Submodule ℂ (ι → ℂ)) : barV (barV V) = V := by
  ext; simp [mem_barV]

lemma barV_eq_self {V : Submodule ℂ (ι → ℂ)} (h : ∀ x ∈ V, star x ∈ V) :
    barV V = V := (show V ≤ barV V from h).antisymm' (fun x hx => by simpa using h _ hx)

lemma star_mem_real {V : Submodule ℂ (ι → ℂ)} (h : barV V = V) {x} :
    star x ∈ V ↔ x ∈ V := by nth_rw 1 [← h]; exact star_mem_barV

/-- Real part as complex vector. -/
def vx : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).re
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

/-- Imaginary part as complex vector. -/
def vy : (ι → ℂ) →ₗ[ℝ] (ι → ℂ) where
  toFun x i := (x i).im
  map_add' := by intros; funext; simp
  map_smul' := by intros; funext; simp [Complex.real_smul]

@[simp] lemma vx_apply (x : ι → ℂ) (i) : vx x i = (x i).re := rfl
@[simp] lemma vy_apply (x : ι → ℂ) (i) : vy x i = (x i).im := rfl

@[simp] lemma vx_add_vy (x : ι → ℂ) : vx x + I • vy x = x := by funext; apply Complex.ext <;> simp

@[simp] lemma vx_sub_vy (x : ι → ℂ) : vx x - I • vy x = star x := by funext; apply Complex.ext <;> simp

@[simp] lemma vx_star (x : ι → ℂ) : vx (star x) = vx x := by ext; simp
@[simp] lemma vy_star (x : ι → ℂ) : vy (star x) = -vy x := by ext; simp
@[simp] lemma star_vx (x : ι → ℂ) : star (vx x) = vx x := by ext; simp
@[simp] lemma star_vy (x : ι → ℂ) : star (vy x) = vy x := by ext; simp

@[simp] lemma vx_I (x : ι → ℂ) : vx (I • x) = -vy x := by ext; simp
@[simp] lemma vy_I (x : ι → ℂ) : vy (I • x) = vx x := by ext; simp

lemma vx_eq (x : ι → ℂ) : vx x = (2 : ℂ)⁻¹ • (x + star x) := by
  funext; apply Complex.ext <;> simp
  ring

lemma vy_eq (x : ι → ℂ) : vy x = (I / 2) • (star x - x) := by
  funext; apply Complex.ext <;> simp
  ring

lemma vx_real {x : ι → ℂ} (h : star x = x) : vx x = x := by
  rw [vx_eq, h, ← two_smul ℂ, inv_smul_smul₀ (by norm_num)]

lemma vy_real {x : ι → ℂ} (h : star x = x) : vy x = 0 := by rw [vy_eq, h]; simp

@[simp] lemma vx_vx (x : ι → ℂ) : vx (vx x) = vx x := vx_real (star_vx _)
@[simp] lemma vy_vx (x : ι → ℂ) : vy (vx x) = 0 := vy_real (star_vx _)
@[simp] lemma vx_vy (x : ι → ℂ) : vx (vy x) = vy x := vx_real (star_vy _)
@[simp] lemma vy_vy (x : ι → ℂ) : vy (vy x) = 0 := vy_real (star_vy _)

lemma vx_mem {V : Submodule ℂ (ι → ℂ)} (h : barV V = V) {x} (hx : x ∈ V) :
    vx x ∈ V := vx_eq x ▸ V.smul_mem _ (V.add_mem hx ((star_mem_real h).mpr hx))

lemma vy_mem {V : Submodule ℂ (ι → ℂ)} (h : barV V = V) {x} (hx : x ∈ V) :
    vy x ∈ V := vy_eq x ▸ V.smul_mem _ (V.sub_mem ((star_mem_real h).mpr hx) hx)

lemma vx_mv [Fintype κ] {A : Matrix ι κ ℂ} (h : barM A = A) (x) :
    vx (A *ᵥ x) = A *ᵥ vx x := by simp only [vx_eq, star_mv, h, mulVec_smul, mulVec_add]

lemma vy_mv [Fintype κ] {A : Matrix ι κ ℂ} (h : barM A = A) (x) :
    vy (A *ᵥ x) = A *ᵥ vy x := by simp only [vy_eq, star_mv, h, mulVec_smul, mulVec_sub]

/-- Alternating pairing over the reals (complexified). -/
@[ext] structure Pairing (ι : Type*) where
  mat : Matrix ι ι ℂ
  skew : matᵀ = -mat
  real : barM mat = mat

namespace Pairing

variable [Fintype ι] (ω : Pairing ι) {x y : ι → ℂ}

def bilin : (ι → ℂ) →ₗ[ℂ] (ι → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (fun x y => x ⬝ᵥ (ω.mat *ᵥ y))
    (by simp [add_dotProduct]) (by simp [smul_dotProduct])
    (by simp [dotProduct_add, mulVec_add]) (by simp [dotProduct_smul, mulVec_smul])

lemma bilin_eq (x y) : ω.bilin x y = x ⬝ᵥ (ω.mat *ᵥ y) := rfl

def rad : Submodule ℂ (ι → ℂ) := LinearMap.ker ω.mat.mulVecLin

lemma comm (x y) : ω.bilin x y = -ω.bilin y x := by
  rw [bilin_eq, bilin_eq, dotProduct_mulVec, ← mulVec_transpose, skew, neg_mulVec,
    neg_dotProduct, dotProduct_comm]

@[simp] lemma self (x) : ω.bilin x x = 0 := by
  have h : 2 * ω.bilin x x = 0 := two_mul _ |>.trans (eq_neg_iff_add_eq_zero.mp (ω.comm x x))
  simpa using h

@[simp] lemma conj_bilin (x y) : conj (ω.bilin x y) = ω.bilin (star x) (star y) := by
  rw [bilin_eq, bilin_eq, conj_dot, star_mv, real]

lemma mem_rad : x ∈ ω.rad ↔ ω.mat *ᵥ x = 0 := Iff.rfl

lemma rad_right (hy : y ∈ ω.rad) (x) : ω.bilin x y = 0 := by
  rw [bilin_eq, ω.mem_rad.mp hy, dotProduct_zero]

lemma rad_left (hx : x ∈ ω.rad) (y) : ω.bilin x y = 0 := by
  rw [comm, ω.rad_right hx, neg_zero]

lemma rad_iff_right : y ∈ ω.rad ↔ ∀ x, ω.bilin x y = 0 := by
  classical
  refine ⟨ω.rad_right, fun h => ω.mem_rad.mpr (funext fun i => ?_)⟩
  simpa [bilin_eq] using h (Pi.single i 1)

lemma rad_iff_left : x ∈ ω.rad ↔ ∀ y, ω.bilin x y = 0 :=
  ⟨ω.rad_left, fun h => ω.rad_iff_right.mpr fun y => by rw [comm, h, neg_zero]⟩

@[simp] lemma barV_rad : barV ω.rad = ω.rad := by
  apply barV_eq_self
  simp only [mem_rad]
  intro x hx
  simpa [star_mv, real] using congrArg star hx

lemma single [DecidableEq ι] (i j) :
    ω.bilin (Pi.single i 1) (Pi.single j 1) = ω.mat i j := by
  rw [bilin_eq, single_dotProduct, mulVec_single]; simp

lemma preserve_iff [Fintype κ] (ν : Pairing κ) (A : Matrix ι κ ℂ) :
    (∀ x y, ω.bilin (A *ᵥ x) (A *ᵥ y) = ν.bilin x y) ↔ Aᵀ * ω.mat * A = ν.mat := by
  classical
  have alg (x y) : ω.bilin (A *ᵥ x) (A *ᵥ y) = x ⬝ᵥ ((Aᵀ * ω.mat * A) *ᵥ y) := by
    rw [bilin_eq, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec x, vecMul_transpose]
  refine ⟨fun h => ext_iff_mulVec.mpr fun y => funext fun i => ?_,
    fun h x y => by rw [alg, h, bilin_eq]⟩
  simpa only [alg, ν.bilin_eq, single_dotProduct, one_mul] using h (Pi.single i 1) y

def area (p : ι → ℂ) : ℝ := (ω.bilin (vx p) (vy p)).re

lemma ofReal_area (p) : (ω.area p : ℂ) = ω.bilin (vx p) (vy p) := by
  exact Complex.conj_eq_iff_re.mp (by simp)

lemma area_eq (p) : (ω.area p : ℂ) = I / 2 * ω.bilin p (star p) := by
  rw [ofReal_area, vx_eq, vy_eq]
  simp
  rw [ω.comm (star p) p]
  ring

@[simp] lemma area_star (p) : ω.area (star p) = -ω.area p := by simp [area]

@[simp] lemma area_smul (c : ℂ) (p) : ω.area (c • p) = ‖c‖^2 * ω.area p := by
  apply Complex.ofReal_injective
  rw [area_eq, Complex.ofReal_mul, area_eq, Complex.ofReal_pow, ← Complex.mul_conj']
  simp [star_smul]; ring

@[simp] lemma area_real_smul (r : ℝ) (p) : ω.area (r • p) = r^2 * ω.area p := by
  simpa using ω.area_smul (r : ℂ) p

lemma area_add_rad (hy : y ∈ ω.rad) (x) : ω.area (x+y) = ω.area x := by
  apply Complex.ofReal_injective
  have hy' : star y ∈ ω.rad := (star_mem_real (barV_rad _)).mpr hy
  simp [area_eq, ω.rad_right hy', ω.rad_left hy]

@[fun_prop] lemma continuous_bilin {X : Type*} [TopologicalSpace X] {f g : X → ι → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => ω.bilin (f x) (g x) := by simp only [bilin_eq]; fun_prop

@[fun_prop] lemma continuous_area : Continuous ω.area := by
  have : Continuous fun p => (ω.area p : ℂ) := by simp only [area_eq]; fun_prop
  have h := Complex.continuous_re.comp this
  exact h

end Pairing
end OAI.NumberTheory.Transcendence.Arcs
