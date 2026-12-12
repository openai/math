module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.AffRep
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Hasse

import Mathlib.Data.Finsupp.Interval
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Data.Int.Interval
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Box of monomials representation

This is a cyclic (also dual-cyclic) variant of the total-degree representation on
monomials (`OAI.NumberTheory.Transcendence.PolyAction`). We need the box instead of a total-degree
truncation to probe all coordinates with a **single** top entry. We also twist by
a character to make this top entry weight zero.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open scoped Matrix
open MvPolynomial

variable {I : Type}

/-- Box of monomials dividing d. -/
@[ext]
structure Box (d : I →₀ ℕ) where
  val : I →₀ ℕ
  le : val ≤ d

namespace Box

variable {d : I →₀ ℕ}

lemma val_injective : Function.Injective (val (d := d)) := fun _ _ => Box.ext

instance : Zero (Box d) := ⟨⟨0, bot_le⟩⟩

instance : Top (Box d) := ⟨⟨d, le_rfl⟩⟩

@[simp] lemma val_zero : (0 : Box d).val = 0 := rfl

@[simp] lemma val_top : (⊤ : Box d).val = d := rfl

instance : Inhabited (Box d) := ⟨0⟩

instance : DecidableEq (Box d) := Classical.typeDecidableEq _

theorem finite : Finite (Box d) := by
  classical
  let e : Set.Iic d ≃ Box d :=
    ⟨fun x => ⟨x, x.property⟩, fun x => ⟨x.val, x.le⟩, fun _ => rfl, fun _ => rfl⟩
  exact Finite.of_equiv _ e

instance : Fintype (Box d) := @Fintype.ofFinite _ finite

variable {R S : Type} [CommRing R] [CommRing S]

/-- Coordinates of the evaluation column. -/
def pt (d : I →₀ ℕ) (x : I → R) (u : Box d) : R :=
  u.val.prod (fun i n => x i ^ n)

@[simp] lemma pt_apply_zero (x : I → R) : pt d x 0 = 1 := by simp [pt]

lemma pt_smul (c : R) (x : I → R) (u : Box d) :
    pt d (c • x) u = c ^ u.val.degree * pt d x u := by
  simp [pt, mul_pow, Finsupp.prod, Finsupp.degree_apply,
    Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]

@[simp] lemma pt_zero : pt d (0 : I → R) = Pi.single 0 1 := by
  ext u
  by_cases hu : u = 0
  · simp [hu]
  have hu' : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
  simpa [hu, zero_pow hu'] using pt_smul (0 : R) 0 u

/-- Recover a polynomial with bounded support from its coefficients in the box. -/
def poly (v : Box d → R) : MvPolynomial I R :=
  ∑ u : Box d, monomial u.val (v u)

lemma coeff_poly (v : Box d → R) (u : Box d) : coeff u.val (poly v) = v u := by
  classical
  simp [poly, coeff_sum, coeff_monomial, val_injective.eq_iff]

lemma coeff_poly_eq_zero (v : Box d → R) {m : I →₀ ℕ} (hm : ¬ m ≤ d) : coeff m (poly v) = 0 := by
  classical
  rw [poly, coeff_sum_apply]
  exact Finset.sum_eq_zero fun u _ => by
    rw [coeff_monomial_apply, ite_eq_right]
    exact fun h => hm (h ▸ u.le)

lemma poly_coeff {f : MvPolynomial I R} (hf : ∀ m, ¬ m ≤ d → coeff m f = 0) :
    poly (fun u : Box d => coeff u.val f) = f := by
  ext m
  change coeff m (poly fun u => coeff u.val f) = coeff m f
  by_cases hm : m ≤ d
  · exact coeff_poly _ ⟨m, hm⟩
  · rw [coeff_poly_eq_zero _ hm, hf _ hm]

lemma eval₂Hom_poly (v : Box d → R) (f : R →+* S) (x : I → S) :
    eval₂Hom f x (poly v) = (fun u => f (v u)) ⬝ᵥ pt d x := by
  simp only [poly, map_sum, eval₂Hom_monomial]; rfl

lemma eval_poly (v : Box d → R) (x : I → R) :
    eval x (poly v) = v ⬝ᵥ pt d x :=
  eval₂Hom_poly _ (.id _) _

lemma poly_eq (v : Box d → R) :
    poly v = (fun u => C (v u)) ⬝ᵥ pt d X := by
  simp only [poly, monomial_eq]; rfl

lemma eq_of_pt {v w : Box d → R}
    (h : (fun u => C (v u)) ⬝ᵥ pt d X = (fun u => C (w u)) ⬝ᵥ pt d X) : v = w := by
  rw [← poly_eq, ← poly_eq] at h
  ext u
  rw [← coeff_poly v u, h, coeff_poly]

lemma matrix_ext {M N : Matrix (Box d) (Box d) R}
    (h : (M.map C) *ᵥ pt d X = (N.map C) *ᵥ pt d X) : M = N :=
  Matrix.ext fun u v => congrFun (eq_of_pt (v := M u) (w := N u) (congrFun h u)) v

/-- Matrix of x ↦ a+c*x, without the scalar twist. -/
def raw (d : I →₀ ℕ) (c : R) (a : I → R) : Matrix (Box d) (Box d) R :=
  .of fun u v => coeff v.val (translate a (monomial u.val 1)) * c ^ v.val.degree

lemma raw_apply (c : R) (a : I → R) (u v : Box d) :
    raw d c a u v =
      u.val.choose v.val * ((u.val - v.val).prod fun i n => a i ^ n) * c ^ v.val.degree := by
  simp [raw, coeff_translate_monomial]

lemma map_raw (f : R →+* S) (c : R) (a : I → R) :
    (raw d c a).map f = raw d (f c) (fun i => f (a i)) := by
  ext u v
  simp [raw_apply, Finsupp.prod]

lemma raw_mulVec_pt (c : R) (a x : I → R) :
    raw d c a *ᵥ pt d x = pt d (a + c • x) := by
  ext u
  let p := translate a (monomial u.val 1)
  have hp : poly (fun v : Box d => coeff v.val p) = p := by
    apply poly_coeff
    intro m hm
    have : ¬ m ≤ u.val := fun h => hm (h.trans u.le)
    simp [p, coeff_translate_monomial, Finsupp.choose_eq_zero_iff.mpr this]
  have h := congrArg (eval (c • x)) hp
  rw [eval_poly] at h
  unfold p at h
  rw [eval_translate, eval_monomial, one_mul] at h
  unfold Matrix.mulVec dotProduct
  simp only [dotProduct, pt_smul] at h
  simpa only [raw, Matrix.of_apply, mul_assoc] using! h

lemma mul_raw (c : R) (a : I → R) (c' : R) (a' : I → R) :
    raw d c a * raw d c' a' = raw d (c*c') (a + c • a') := by
  apply matrix_ext
  rw [Matrix.map_mul, map_raw, map_raw, map_raw, ← Matrix.mulVec_mulVec]
  rw [raw_mulVec_pt, raw_mulVec_pt, raw_mulVec_pt]
  congr 1
  ext
  simp [mul_assoc, add_assoc]

lemma raw_diag (c : R) :
    raw d c 0 = Matrix.diagonal (fun u => c ^ u.val.degree) := by
  classical
  ext u v
  by_cases h : u = v <;>
    simp [raw, coeff_monomial, val_injective.eq_iff, h]

@[simp] lemma raw_one : raw d (1 : R) 0 = 1 := by
  ext
  simp [raw_diag, Matrix.diagonal_apply, Matrix.one_apply]

lemma raw_const (a : I → R) (x : Box d → R) :
    raw d 0 a *ᵥ x = x 0 • pt d a := by
  rw [show raw d 0 a = raw d 0 a * raw d 0 0 by simp [mul_raw],
    ← Matrix.mulVec_mulVec]
  have h : raw d 0 0 *ᵥ x = x 0 • pt d 0 := by
    ext u
    rw [raw_diag, Matrix.mulVec_diagonal]
    by_cases hu : u = 0
    · simp [hu]
    have : u.val.degree ≠ 0 := fun h => hu (Box.ext ((Finsupp.degree_eq_zero_iff _).mp h))
    simp [hu, zero_pow this]
  rw [h, Matrix.mulVec_smul, raw_mulVec_pt, zero_smul, add_zero]

/-- The degree box itself supplies integral probes. -/
def grid (u : Box d) (i : I) : ℤ := u.val i

lemma eq_zero_of_pt [IsDomain R] [Infinite R] {v : Box d → R}
    (h : ∀ x, v ⬝ᵥ pt d x = 0) : v = 0 := by
  have hp : poly v = 0 := MvPolynomial.funext fun x => by rw [eval_poly, h, map_zero]
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]

private lemma eq_zero_of_grid [Finite I] {v : Box d → ℤ}
    (h : ∀ u : Box d, v ⬝ᵥ pt d (grid u) = 0) : v = 0 := by
  have hp : poly v = 0 := by
    apply eq_zero_of_eval_zero_at_prod_finset _ (fun i => Finset.Icc 0 (d i : ℤ))
    · intro i
      rw [Int.card_Icc]
      suffices degreeOf i (poly v) ≤ d i by omega
      apply degreeOf_le_iff.mpr
      intro m hm
      have : m ≤ d := by
        by_contra hmd; exact (mem_support_iff.mp hm) (coeff_poly_eq_zero _ hmd)
      exact this i
    · intro x hx
      simp only [Finset.mem_Icc] at hx
      let m : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => (x i).toNat
      have hm : m ≤ d := by
        intro i
        simpa [m] using Int.toNat_le.mpr (hx i).2
      have hg : grid (d := d) ⟨m, hm⟩ = x := by
        ext i; simpa [grid, m] using Int.toNat_of_nonneg (hx i).1
      rw [eval_poly, ← hg]
      exact h _
  ext u; rw [← coeff_poly v u, hp, coeff_zero_apply, Pi.zero_apply]

lemma probe_det [Finite I] :
    (Matrix.of fun u v : Box d => raw d 1 (grid u) ⊤ v).det ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx'⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let r (v : Box d) : Box d := ⟨d - v.val, tsub_le_self⟩
  have hr : Function.Involutive r := fun v => Box.ext (tsub_tsub_cancel_of_le v.le)
  let y (v : Box d) := (d.choose (r v).val : ℤ) * x (r v)
  have hy : y = 0 := by
    apply eq_zero_of_grid
    intro u
    rw [dotProduct, ← Equiv.sum_comp (hr.toPerm r)]
    refine Eq.trans ?_ (congrFun hx' u)
    apply Finset.sum_congr rfl
    intro v _
    change ((d.choose (r (r v)).val : ℤ) * x (r (r v))) * pt d (grid u) (r v) =
      raw d 1 (grid u) ⊤ v * x v
    rw [hr, mul_right_comm, raw_apply, one_pow, mul_one]
    rfl
  apply hx
  ext v
  have hv : (d.choose v.val : ℤ) * x v = 0 := by
    simpa [y, hr v] using congrFun hy (r v)
  have : (d.choose v.val : ℤ) ≠ 0 := by
    exact_mod_cast Finsupp.choose_ne_zero_iff.mpr v.le
  exact (mul_eq_zero.mp hv).resolve_left this

variable [Finite I]

def rep (d : I →₀ ℕ) : AffRep I (Box d) where
  mat {R} _ c a := (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a
  map_mat f c a := by
    rw [← map_inv]
    change _ = (f ↑(c⁻¹)) ^ d.degree • raw d (f c) _
    rw [← map_raw f]
    ext u v
    simp
  mat_one := by simp
  mul_mat c a c' a' := by
    rw [Matrix.smul_mul, Matrix.mul_smul, mul_raw, smul_smul, mul_inv, Units.val_mul, mul_pow]
    rfl
  reader := ⊤
  read_mat c x := by
    rw [Matrix.smul_mulVec, Pi.smul_apply, raw_diag, Matrix.mulVec_diagonal,
      smul_eq_mul, val_top, ← mul_assoc, ← mul_pow, Units.inv_mul, one_pow, one_mul]
  probe := grid
  probe_det := by simpa using probe_det (d := d)

lemma mat_eq (c : Rˣ) (a : I → R) :
    (rep d).mat c a = (↑(c⁻¹) : R) ^ d.degree • raw d (c : R) a := rfl

lemma raw_eq (c : Rˣ) (a : I → R) :
    raw d (c : R) a = (c : R) ^ d.degree • (rep d).mat c a := by
  rw [mat_eq, smul_smul, ← mul_pow, Units.mul_inv, one_pow, one_smul]

lemma mat_mulVec_origin (c : Rˣ) (a : I → R) :
    (rep d).mat c a *ᵥ Pi.single 0 1 = (↑(c⁻¹) : R) ^ d.degree • pt d a := by
  rw [mat_eq, Matrix.smul_mulVec, ← pt_zero, raw_mulVec_pt, smul_zero, add_zero]

/-- Cube containing all monomials up to a total degree cutoff. -/
def cube (I : Type) [Finite I] (k : ℕ) : I →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => k

@[simp] lemma cube_apply (k : ℕ) (i : I) : cube I k i = k := by simp [cube]

lemma poly_coeff_cube {k : ℕ} {f : MvPolynomial I R} (hf : f.totalDegree ≤ k) :
    poly (fun u : Box (cube I k) => coeff u.val f) = f := by
  apply poly_coeff
  intro m hm
  by_contra h
  apply hm
  intro i
  rw [cube_apply]
  exact (Finsupp.le_degree i m).trans ((le_totalDegree (mem_support_iff.mpr h)).trans hf)

instance {k : ℕ} [NeZero k] [Nonempty I] : Nontrivial (Box (cube I k)) := by
  refine ⟨⊤, 0, fun h => NeZero.ne k ?_⟩
  simpa using DFunLike.congr_fun (congrArg val h) (Classical.ofNonempty : I)

omit [Finite I] in
lemma map_dot_raw (f : R →+* S) (v w : Box d → R) (c : R) (a : I → R) :
    f (v ⬝ᵥ raw d c a *ᵥ w) =
      (fun i => f (v i)) ⬝ᵥ raw d (f c) (fun i => f (a i)) *ᵥ (fun i => f (w i)) := by
  rw [RingHom.map_dotProduct, ← map_raw]
  congr 1
  exact _root_.funext (f.map_mulVec _ _)

omit [Finite I] in
lemma dot_raw_eq_zero [IsDomain R] {v w : Box d → R}
    {s t : Set R} (hs : s.Infinite) (ht : t.Infinite)
    (h : ∀ c ∈ s, ∀ a, (∀ i, a i ∈ t) → v ⬝ᵥ raw d c a *ᵥ w = 0)
    (c : R) (a : I → R) : v ⬝ᵥ raw d c a *ᵥ w = 0 := by
  let p : MvPolynomial (Option I) R :=
    (fun i => C (v i)) ⬝ᵥ raw d (X none) (fun i => X (some i)) *ᵥ (fun i => C (w i))
  have he (x : Option I → R) :
      eval x p = v ⬝ᵥ raw d (x none) (fun i => x (some i)) *ᵥ w := by simp [p, map_dot_raw]
  have hp : p = 0 := by
    apply MvPolynomial.funext_set (Option.elim · s (fun _ => t)) (by rintro (_|i); exact hs; exact ht)
    intro x hx
    rw [he, map_zero]
    exact h _ (hx none (Set.mem_univ _)) _ fun i => hx (some i) (Set.mem_univ _)
  simpa only [hp, map_zero] using! (he (Option.elim · c a)).symm

end Box
end OAI.NumberTheory.Transcendence.PadicLogarithms
