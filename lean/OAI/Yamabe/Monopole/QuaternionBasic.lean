module

public import Mathlib.Analysis.Quaternion
public import Mathlib.Analysis.Complex.Circle

namespace OAI

/-!
# Unit quaternions and their Lie algebra

Concrete coordinate convention Z,X,Y ←→ i,k,j.
-/

@[expose] public noncomputable section

namespace Yamabe.Monopole

open scoped Quaternion
open Metric Function

/-- Axis space of imaginary quaternions / infinitesimal Sp(1).
Axes `Z,X,Y` correspond to `i,k,j` as quaternions.
-/
def ImaginaryQuaternion := EuclideanSpace ℝ (Fin 3)

namespace ImaginaryQuaternion

instance : NormedAddCommGroup ImaginaryQuaternion :=
  inferInstanceAs (NormedAddCommGroup (EuclideanSpace ℝ (Fin 3)))
instance : InnerProductSpace ℝ ImaginaryQuaternion :=
  inferInstanceAs (InnerProductSpace ℝ (EuclideanSpace ℝ (Fin 3)))
instance : FiniteDimensional ℝ ImaginaryQuaternion :=
  inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))

def vec : ImaginaryQuaternion ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearIsometryEquiv.refl ℝ _

@[coe] def coord (u : ImaginaryQuaternion) : Fin 3 → ℝ := fun i => vec u i

instance : CoeFun ImaginaryQuaternion (fun _ ↦ Fin 3 → ℝ) :=
  ⟨coord⟩

variable (u v : ImaginaryQuaternion) (i : Fin 3)

@[simp] theorem vec_apply : vec u i = u i := rfl
@[simp] theorem vec_symm_apply (w : EuclideanSpace ℝ (Fin 3)) : vec.symm w i = w i := rfl

@[ext] theorem ext {u v : ImaginaryQuaternion} (h : ∀ i, u i = v i) : u = v := by
  apply vec.injective
  ext i; exact h i

@[simp] theorem zero_apply : (0 : ImaginaryQuaternion) i = 0 := rfl
@[simp] theorem add_apply : (u + v) i = u i + v i := rfl
@[simp] theorem neg_apply : (-u) i = -u i := rfl
@[simp] theorem sub_apply : (u - v) i = u i - v i := rfl
@[simp] theorem smul_apply (r : ℝ) : (r • u) i = r * u i := rfl

def proj (i : Fin 3) : ImaginaryQuaternion →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp vec.toContinuousLinearEquiv.toContinuousLinearMap

@[simp] theorem proj_apply : proj i u = u i := rfl

@[simp] theorem sum_apply {ι : Type*} (s : Finset ι) (f : ι → ImaginaryQuaternion) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i := map_sum (proj i) _ _

def ofFun (f : Fin 3 → ℝ) : ImaginaryQuaternion := vec.symm (WithLp.toLp 2 f)
@[simp] theorem ofFun_apply (f : Fin 3 → ℝ) : ofFun f i = f i := rfl

def mk (z x y : ℝ) : ImaginaryQuaternion := ofFun ![z, x, y]
@[simp] theorem mk_apply (z x y : ℝ) : mk z x y i = ![z, x, y] i := rfl

@[simp] theorem mk_eta : mk (u 0) (u 1) (u 2) = u := by
  ext i; fin_cases i <;> rfl

def basis : OrthonormalBasis (Fin 3) ℝ ImaginaryQuaternion := EuclideanSpace.basisFun _ _

@[simp] theorem basis_apply (i j : Fin 3) : basis i j = if j = i then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin 3) ℝ i) j = _
  rw [EuclideanSpace.basisFun_apply]; exact PiLp.single_apply ..

@[simp] theorem basis_repr : basis.repr = vec := rfl

abbrev Z : ImaginaryQuaternion := basis 0
abbrev X : ImaginaryQuaternion := basis 1
abbrev Y : ImaginaryQuaternion := basis 2

theorem inner_def : inner ℝ u v = ∑ i, u i * v i := by

  rw [← vec.inner_map_map, PiLp.inner_apply]
  simp [mul_comm]

/-- Axis coordinates `Z,X,Y` as imaginary quaternion, on basis `i,k,j`. -/
def quat : ImaginaryQuaternion →L[ℝ] ℍ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun u => ⟨0, u 0, u 2, u 1⟩
    map_add' := by intros; ext <;> simp
    map_smul' := by intros; ext <;> simp
  }

@[simp] theorem quat_re : (quat u).re = 0 := rfl
@[simp] theorem quat_imI : (quat u).imI = u 0 := rfl
@[simp] theorem quat_imJ : (quat u).imJ = u 2 := rfl
@[simp] theorem quat_imK : (quat u).imK = u 1 := rfl

/-- Imaginary quaternion part, in axis coordinates. -/
def im : ℍ →L[ℝ] ImaginaryQuaternion :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => mk q.imI q.imK q.imJ
    map_add' := by intros; ext i; fin_cases i <;> simp
    map_smul' := by intros; ext i; fin_cases i <;> simp
  }

@[simp] theorem im_apply (q : ℍ) : im q i = ![q.imI, q.imK, q.imJ] i := rfl

@[simp] theorem im_quat : im (quat u) = u := mk_eta u

@[simp] theorem quat_im (q : ℍ) : quat (im q) = q.im := by ext <;> simp

theorem quat_injective : Injective quat := (show LeftInverse im quat from im_quat).injective

@[simp] theorem star_quat : star (quat u) = -quat u := by ext <;> simp

@[simp] theorem inner_quat : inner ℝ (quat u) (quat v) = inner ℝ u v := by
  rw [Quaternion.inner_def, inner_def, Fin.sum_univ_three]
  simp
  ring

@[simp] theorem norm_quat : ‖quat u‖ = ‖u‖ := by
  rw [norm_eq_sqrt_real_inner, inner_quat, ← norm_eq_sqrt_real_inner]

@[simp] theorem finrank : Module.finrank ℝ ImaginaryQuaternion = 3 := by
  rw [vec.toLinearEquiv.finrank_eq]
  simp

end ImaginaryQuaternion

/-- The group of unit quaternions. -/
def Sp1 : Type := sphere (0 : ℍ) 1

namespace Sp1

instance : Group Sp1 := inferInstanceAs (Group (sphere (0 : ℍ) 1))
instance : HasDistribNeg Sp1 := inferInstanceAs (HasDistribNeg (sphere (0 : ℍ) 1))
instance : MetricSpace Sp1 := inferInstanceAs (MetricSpace (sphere (0 : ℍ) 1))
instance : CompactSpace Sp1 := inferInstanceAs (CompactSpace (sphere (0 : ℍ) 1))
instance : IsTopologicalGroup Sp1 := inferInstanceAs (IsTopologicalGroup (sphere (0 : ℍ) 1))
instance : ContinuousNeg Sp1 := inferInstanceAs (ContinuousNeg (sphere (0 : ℍ) 1))

@[coe] def coe (g : Sp1) : ℍ := g.1

instance : CoeOut Sp1 ℍ := ⟨coe⟩

@[ext] theorem ext {g h : Sp1} (hgh : (g : ℍ) = h) : g = h := Subtype.ext hgh

theorem coe_injective : Injective coe := @ext

@[simp] theorem coe_inj {g h : Sp1} : (g : ℍ) = h ↔ g = h := coe_injective.eq_iff

def mk (q : ℍ) (h : ‖q‖ = 1) : Sp1 := ⟨q, mem_sphere_zero_iff_norm.mpr h⟩

variable (g h : Sp1)

@[simp] theorem norm_coe : ‖(g : ℍ)‖ = 1 := mem_sphere_zero_iff_norm.mp g.2

@[simp] theorem normSq_coe : Quaternion.normSq (g : ℍ) = 1 := by
  simp [Quaternion.normSq_eq_norm_mul_self]

@[simp] theorem coe_ne_zero : (g : ℍ) ≠ 0 := by
  intro h
  simpa [h] using norm_coe g

@[simp] theorem coe_mk (q : ℍ) (h) : (mk q h : ℍ) = q := rfl

@[simp] theorem mk_coe : mk (g : ℍ) (norm_coe g) = g := rfl

@[simp, norm_cast] theorem coe_one : ((1 : Sp1) : ℍ) = 1 := rfl

@[simp, norm_cast] theorem coe_mul : ((g * h : Sp1) : ℍ) = (g : ℍ) * h := rfl

theorem coe_inv_inv : ((g⁻¹ : Sp1) : ℍ) = (g : ℍ)⁻¹ := rfl

@[simp] theorem coe_inv : ((g⁻¹ : Sp1) : ℍ) = star (g : ℍ) := by
  simp [coe_inv_inv, Quaternion.inv_def]

@[simp, norm_cast] theorem coe_neg : ((-g : Sp1) : ℍ) = -(g : ℍ) := rfl

@[simp, norm_cast] theorem coe_pow (n : ℕ) : ((g ^ n : Sp1) : ℍ) = (g : ℍ) ^ n := rfl

theorem dist_def : dist g h = ‖(g : ℍ) - h‖ := dist_eq_norm (g : ℍ) _

theorem isometry_coe : Isometry coe := fun _ _ => rfl

@[fun_prop] theorem continuous_coe : Continuous coe := isometry_coe.continuous

@[simp] theorem dist_mul_left (k g h : Sp1) : dist (k*g) (k*h) = dist g h := by
  simp [dist_def, ← mul_sub]

@[simp] theorem dist_mul_right (g h k : Sp1) : dist (g*k) (h*k) = dist g h := by
  simp [dist_def, ← sub_mul]

instance : IsIsometricSMul Sp1 Sp1 :=
  ⟨fun g => Isometry.of_dist_eq (dist_mul_left g)⟩

instance : IsIsometricSMul Sp1ᵐᵒᵖ Sp1 :=
  ⟨fun g => Isometry.of_dist_eq (fun h k => dist_mul_right h k g.unop)⟩

def coeHom : Sp1 →* ℍ where
  toFun := coe
  map_one' := coe_one
  map_mul' := coe_mul

@[simp] theorem coeHom_apply : coeHom g = (g : ℍ) := rfl

/-- Quaternionic unit i=Z. -/
def i : Sp1 := mk (ImaginaryQuaternion.quat ImaginaryQuaternion.Z) (by simp [ImaginaryQuaternion.Z])

/-- Quaternionic unit j=Y. -/
def j : Sp1 := mk (ImaginaryQuaternion.quat ImaginaryQuaternion.Y) (by simp [ImaginaryQuaternion.Y])

/-- Quaternionic unit k=X. -/
def k : Sp1 := mk (ImaginaryQuaternion.quat ImaginaryQuaternion.X) (by simp [ImaginaryQuaternion.X])

@[simp] theorem coe_i : (i : ℍ) = ImaginaryQuaternion.quat ImaginaryQuaternion.Z := rfl
@[simp] theorem coe_j : (j : ℍ) = ImaginaryQuaternion.quat ImaginaryQuaternion.Y := rfl
@[simp] theorem coe_k : (k : ℍ) = ImaginaryQuaternion.quat ImaginaryQuaternion.X := rfl

end Sp1

namespace Sp1

open scoped ComplexConjugate

/-- Quaternion projection a for q=a+bj. -/
def qa : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => ⟨q.re, q.imI⟩
    map_add' := by intros; apply Complex.ext <;> simp
    map_smul' := by intros; apply Complex.ext <;> simp
  }

/-- Quaternion projection b for q=a+bj. -/
def qb : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun q => ⟨q.imJ, q.imK⟩
    map_add' := by intros; apply Complex.ext <;> simp
    map_smul' := by intros; apply Complex.ext <;> simp
  }

variable (q r : ℍ) (g h : Sp1)

@[simp] theorem qa_re : (qa q).re = q.re := rfl
@[simp] theorem qa_im : (qa q).im = q.imI := rfl
@[simp] theorem qb_re : (qb q).re = q.imJ := rfl
@[simp] theorem qb_im : (qb q).im = q.imK := rfl

@[simp] theorem qa_one : qa 1 = 1 := rfl
@[simp] theorem qb_one : qb 1 = 0 := rfl

theorem qa_mul : qa (q*r) = qa q * qa r - qb q * conj (qb r) := by
  apply Complex.ext <;> simp <;> ring

theorem qb_mul : qb (q*r) = qa q * qb r + qb q * conj (qa r) := by
  apply Complex.ext <;> simp <;> ring

@[simp] theorem qa_star : qa (star q) = conj (qa q) := by
  apply Complex.ext <;> simp

@[simp] theorem qb_star : qb (star q) = - qb q := rfl

@[simp] theorem qab_eta : ((qa q : ℂ) : ℍ) + ((qb q : ℂ) : ℍ) * (j : ℍ) = q := by
  ext <;> simp [ImaginaryQuaternion.Y]

theorem qab_normSq : Complex.normSq (qa q) + Complex.normSq (qb q) =
    Quaternion.normSq q := by
  rw [Quaternion.normSq_def']
  simp [Complex.normSq_apply]
  ring

def a (g : Sp1) : ℂ := qa (g : ℍ)
def b (g : Sp1) : ℂ := qb (g : ℍ)

@[simp] theorem qa_coe : qa (g : ℍ) = g.a := rfl
@[simp] theorem qb_coe : qb (g : ℍ) = g.b := rfl

theorem a_re : g.a.re = (g : ℍ).re := rfl
theorem a_im : g.a.im = (g : ℍ).imI := rfl
theorem b_re : g.b.re = (g : ℍ).imJ := rfl
theorem b_im : g.b.im = (g : ℍ).imK := rfl

@[simp] theorem a_one : a 1 = 1 := rfl
@[simp] theorem b_one : b 1 = 0 := rfl

theorem a_mul : (g*h).a = g.a * h.a - g.b * conj h.b := qa_mul _ _
theorem b_mul : (g*h).b = g.a * h.b + g.b * conj h.a := qb_mul _ _

@[simp] theorem a_inv : (g⁻¹).a = conj g.a := by
  unfold a
  rw [coe_inv, qa_star]

@[simp] theorem b_inv : (g⁻¹).b = -g.b := by
  unfold b
  rw [coe_inv, qb_star]

@[simp] theorem a_neg : (-g).a = -g.a := rfl
@[simp] theorem b_neg : (-g).b = -g.b := rfl

@[fun_prop] theorem continuous_a : Continuous a := qa.continuous.comp continuous_coe
@[fun_prop] theorem continuous_b : Continuous b := qb.continuous.comp continuous_coe

@[simp] theorem ab_eta : (g.a : ℍ) + (g.b : ℍ) * (j : ℍ) = (g : ℍ) := qab_eta _

theorem ext_ab {g h : Sp1} (ha : g.a = h.a) (hb : g.b = h.b) : g = h := by
  apply ext
  rw [← ab_eta, ha, hb, ab_eta]

@[simp] theorem ab_normSq : Complex.normSq g.a + Complex.normSq g.b = 1 :=
  (qab_normSq _).trans g.normSq_coe

theorem ab_unit : g.a * conj g.a + g.b * conj g.b = 1 := by
  rw [Complex.mul_conj, Complex.mul_conj, ← Complex.ofReal_add, ab_normSq, Complex.ofReal_one]

/-- A pair of complex coordinates of unit norm viewed as a unit quaternion. -/
def ofAB (a b : ℂ) (h : Complex.normSq a + Complex.normSq b = 1) : Sp1 :=
  let q : ℍ := ⟨a.re,a.im,b.re,b.im⟩
  mk q (by
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, ← qab_normSq]
    change Real.sqrt (Complex.normSq a + Complex.normSq b) = 1
    rw [h, Real.sqrt_one])

@[simp] theorem a_ofAB (a b : ℂ) (h) : (ofAB a b h).a = a := rfl
@[simp] theorem b_ofAB (a b : ℂ) (h) : (ofAB a b h).b = b := rfl

@[simp] theorem ofAB_eta : ofAB g.a g.b g.ab_normSq = g := rfl

@[simp] theorem a_i : i.a = Complex.I := by
  apply Complex.ext <;> simp [a_re, a_im, ImaginaryQuaternion.Z]
@[simp] theorem b_i : i.b = 0 := by
  apply Complex.ext <;> simp [b_re, b_im, ImaginaryQuaternion.Z]
@[simp] theorem a_j : j.a = 0 := by
  apply Complex.ext <;> simp [a_re, a_im, ImaginaryQuaternion.Y]
@[simp] theorem b_j : j.b = 1 := by
  apply Complex.ext <;> simp [b_re, b_im, ImaginaryQuaternion.Y]
@[simp] theorem a_k : k.a = 0 := by
  apply Complex.ext <;> simp [a_re, a_im, ImaginaryQuaternion.X]
@[simp] theorem b_k : k.b = Complex.I := by
  apply Complex.ext <;> simp [b_re, b_im, ImaginaryQuaternion.X]

/-- Inclusion of the standard maximal torus. -/
def diag : Circle →* Sp1 where
  toFun z := ofAB z 0 (by simp)
  map_one' := rfl
  map_mul' := by intros; apply ext_ab <;> simp [a_mul, b_mul]

@[simp] theorem a_diag (z : Circle) : (diag z).a = z := rfl
@[simp] theorem b_diag (z : Circle) : (diag z).b = 0 := rfl

@[simp] theorem coe_diag (z : Circle) : (diag z : ℍ) = ((z : ℂ) : ℍ) := rfl

@[fun_prop] theorem continuous_diag : Continuous diag := by
  have h := Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional
  exact isometry_coe.isEmbedding.continuous_iff.mpr (h.comp continuous_subtype_val)

theorem diag_injective : Injective diag := fun _ _ h => Circle.ext (congr_arg a h)

/-- Fundamental complex doublet representation at the quaternion algebra level. -/
def qmat : ℍ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun q := !![qa q, qb q; -conj (qb q), conj (qa q)]
  map_zero' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_add' := by intros; ext i j; fin_cases i <;> fin_cases j <;> simp; ring
  map_mul' := by
    intros
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [qa_mul, qb_mul, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  commutes' r := by
    have h1 : qa (r : ℍ) = r := rfl
    have h2 : qb (r : ℍ) = 0 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;> rw [Matrix.algebraMap_matrix_apply] <;>
      simp [h1,h2]

def mat : Sp1 →* Matrix (Fin 2) (Fin 2) ℂ :=
  qmat.toMonoidHom.comp coeHom

@[simp] theorem qmat_coe : qmat (g : ℍ) = mat g := rfl

theorem mat_apply : mat g = !![g.a, g.b; -conj g.b, conj g.a] := rfl
@[simp] theorem mat_00 : mat g 0 0 = g.a := rfl
@[simp] theorem mat_01 : mat g 0 1 = g.b := rfl
@[simp] theorem mat_10 : mat g 1 0 = -conj g.b := rfl
@[simp] theorem mat_11 : mat g 1 1 = conj g.a := rfl

end Sp1

instance : IsIsometricSMul Circle Circle :=
  ⟨fun c => Isometry.of_dist_eq (by
    intro x y
    change dist ((c : ℂ) * x) ((c : ℂ) * y) = dist (x : ℂ) (y : ℂ)
    simp [dist_eq_norm, ← mul_sub])⟩

instance : IsIsometricSMul Circleᵐᵒᵖ Circle :=
  ⟨fun c => Isometry.of_dist_eq (by
    intro x y
    change dist ((x : ℂ) * c.unop) ((y : ℂ) * c.unop) = dist (x : ℂ) (y : ℂ)
    simp [dist_eq_norm, ← sub_mul])⟩

end Yamabe.Monopole

end

end OAI
