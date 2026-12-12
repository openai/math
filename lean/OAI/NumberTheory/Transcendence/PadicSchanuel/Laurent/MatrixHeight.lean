module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Heights of Laurent polynomial matrices

We evaluate Laurent polynomial matrices on the unit torus at each place
and bound their operator norms. These bounds are stable under tensor
products and shifts by Laurent monomials. The averaged height uses the
same majorant construction as for univariate polynomial matrices.

This file adapts `OAI.NumberTheory.Transcendence.Schanuel.MatrixHeight.Basic`
to Laurent polynomials in finitely many variables.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicSchanuel
open OAI.NumberTheory.Transcendence.Schanuel
open AddMonoidAlgebra Places
open scoped Matrix Matrix.Norms.L2Operator Kronecker

/-- Laurent polynomials with complex coefficients in variables indexed by `I`. -/
abbrev Laurent (I : Type) := AddMonoidAlgebra ℂ (I → ℤ)

namespace Laurent

variable {I : Type} [Fintype I]

/-- The Laurent monomial with exponent vector `a` evaluated at `z`. -/
def powz (z : I → ℂˣ) (a : I → ℤ) : ℂˣ := ∏ i, z i ^ a i

lemma powz_zero (z : I → ℂˣ) : powz z 0 = 1 := by simp [powz]

lemma powz_add (z : I → ℂˣ) (a b : I → ℤ) : powz z (a + b) = powz z a * powz z b := by
  simp [powz, zpow_add, Finset.prod_mul_distrib]

lemma powz_mul (z y : I → ℂˣ) (a : I → ℤ) : powz (z * y) a = powz z a * powz y a := by
  simp [powz, mul_zpow, Finset.prod_mul_distrib]

lemma powz_single [DecidableEq I] (z : I → ℂˣ) (i : I) (m : ℤ) :
    powz z (Pi.single i m) = z i ^ m := by
  simp [powz, Pi.single_apply, apply_ite]

lemma map_powz (σ : ℂ →+* ℂ) (z : I → ℂˣ) (a : I → ℤ) :
    σ (powz z a) = powz (fun i => Units.map σ.toMonoidHom (z i)) a :=
  congrArg Units.val (show Units.map σ.toMonoidHom (powz z a) =
      powz (fun i => Units.map σ.toMonoidHom (z i)) a from by simp [powz])

lemma abv_powz (v : AbsoluteValue ℂ ℝ) (z : I → ℂˣ) (a : I → ℤ) :
    v (powz z a) = ∏ i, v (z i) ^ a i := by
  simp [powz]

lemma abv_powz_one (v : AbsoluteValue ℂ ℝ) {z : I → ℂˣ} (h : ∀ i, v (z i) = 1)
    (a : I → ℤ) : v (powz z a) = 1 := by simp [abv_powz, h]

lemma log_abv_powz (v : AbsoluteValue ℂ ℝ) (z : I → ℂˣ) (a : I → ℤ) :
    Real.log (v (powz z a)) = ∑ i, (a i : ℝ) * Real.log (v (z i)) := by
  rw [abv_powz, Real.log_prod (by intro i _; exact zpow_ne_zero _ (v.pos (z i).ne_zero).ne')]
  simp [Real.log_zpow]

/-- Evaluate a Laurent polynomial after applying the coefficient embedding. -/
def eval (σ : ℂ →+* ℂ) (z : I → ℂˣ) : Laurent I →+* ℂ :=
  liftNCRingHom σ
    { toFun := fun a => (powz z a.toAdd : ℂ)
      map_one' := by simp [powz_zero]
      map_mul' := by simp [powz_add] }
    (fun _ _ => Commute.all _ _)

lemma eval_single (σ : ℂ →+* ℂ) (z : I → ℂˣ) (a : I → ℤ) (c : ℂ) :
    eval σ z (single a c) = σ c * powz z a := by
  simp [eval]

lemma eval_eq_sum (σ : ℂ →+* ℂ) (z : I → ℂˣ) (f : Laurent I) {s : Finset (I → ℤ)}
    (hs : f.coeff.support ⊆ s) :
    eval σ z f = ∑ a ∈ s, (powz z a : ℂ) * σ (f.coeff a) := by
  have : eval σ z f = ∑ a ∈ f.coeff.support, σ (f.coeff a) * (powz z a : ℂ) := rfl
  rw [this]
  simp_rw [mul_comm _ ((powz z _ : ℂ))]
  exact Finset.sum_subset hs fun a _ ha => by simp [Finsupp.notMem_support_iff.mp ha]

lemma map_eval (σ τ : ℂ →+* ℂ) (z : I → ℂˣ) (f : Laurent I) :
    σ (eval τ z f) = eval (σ.comp τ) (fun i => Units.map σ.toMonoidHom (z i)) f := by
  rw [eval_eq_sum _ _ _ (Finset.Subset.refl _), eval_eq_sum _ _ _ (Finset.Subset.refl _)]
  simp [map_powz]

abbrev C : ℂ →+* Laurent I := singleZeroRingHom

lemma eval_C (σ : ℂ →+* ℂ) (z : I → ℂˣ) (c : ℂ) :
    eval σ z (C c) = σ c := by
  simp [C, eval_single, powz_zero]

section

variable {X Y U V : Type}

/-- Coefficient matrix. -/
def coeffMat (A : Matrix X Y (Laurent I)) (a : I → ℤ) : Matrix X Y ℂ :=
  A.map (fun f => f.coeff a)

variable (σ : ℂ →+* ℂ) (z : I → ℂˣ)

/-- Evaluate each entry of a Laurent matrix after applying the coefficient embedding. -/
def run (A : Matrix X Y (Laurent I)) : Matrix X Y ℂ :=
  A.map (eval σ z)

lemma run_zero : run σ z (0 : Matrix X Y (Laurent I)) = 0 :=
  Matrix.map_zero _ (map_zero _)
lemma run_one [DecidableEq X] : run σ z (1 : Matrix X X (Laurent I)) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

variable (A B : Matrix X Y (Laurent I))

lemma run_apply (i j) : run σ z A i j = eval σ z (A i j) := rfl

lemma run_add : run σ z (A+B) = run σ z A + run σ z B :=
  Matrix.map_add _ (map_add _) _ _
lemma run_sub : run σ z (A-B) = run σ z A - run σ z B :=
  Matrix.map_sub _ (map_sub _) _ _
lemma run_neg : run σ z (-A) = -run σ z A :=
  Matrix.map_neg _ (map_neg _) _
lemma run_sum {j : Type*} (s : Finset j) (f : j → Matrix X Y (Laurent I)) :
    run σ z (∑ i ∈ s, f i) = ∑ i ∈ s, run σ z (f i) := by
  ext; simp only [run, Matrix.sum_apply, Matrix.map_apply, map_sum]

lemma run_mul [Fintype Y] (D : Matrix Y V (Laurent I)) :
    run σ z (A * D) = run σ z A * run σ z D :=
  Matrix.map_mul
lemma run_smul (r : Laurent I) : run σ z (r • A) = eval σ z r • run σ z A := by
  ext i j; exact map_mul (eval σ z) _ _
lemma run_kronecker (D : Matrix U V (Laurent I)) :
    run σ z (A ⊗ₖ D) = run σ z A ⊗ₖ run σ z D := by
  ext i j; exact map_mul (eval σ z) _ _
lemma run_submatrix (f : U → X) (g : V → Y) :
    run σ z (A.submatrix f g) = (run σ z A).submatrix f g := rfl

lemma run_eq_sum {s : Finset (I → ℤ)}
    (hs : ∀ i j, (A i j).coeff.support ⊆ s) :
    run σ z A = ∑ a ∈ s, (powz z a : ℂ) • (coeffMat A a).map σ := by
  ext i j
  simp only [run_apply, Matrix.sum_apply, Matrix.smul_apply]
  exact eval_eq_sum _ _ _ (hs i j)

lemma run_at_apply :
    run σ (fun i => Units.map σ.toMonoidHom (z i)) A =
      (run (.id ℂ) z A).map σ := by
  ext; exact (map_eval σ (.id ℂ) z _).symm

lemma run_map_C (T : Matrix X Y ℂ) :
    run σ z (T.map C) = T.map σ := by
  ext; exact eval_C _ _ _

end

variable {X Y U V : Type}
variable [Fintype X] [Fintype Y] [DecidableEq Y]
variable [Fintype U] [Fintype V] [DecidableEq V]

/-- A uniform local operator height bound over the unit torus. -/
def Pays (v : Place) (b : ℝ) (A : Matrix X Y (Laurent I)) : Prop :=
  ∀ z : I → ℂˣ, (∀ i, v.abv (z i) = 1) → MatrixHeight.LocalBound v b (run (.id ℂ) z A)

/-- An averaged majorant for the local operator heights. -/
def Paid (μ : Law) (b : ℝ) (A : Matrix X Y (Laurent I)) : Prop :=
  MatrixHeight.MeanMajorant μ b (fun v c => Pays v c A)

variable {μ : Law} {v : Place} {b c : ℝ} {A B : Matrix X Y (Laurent I)}

namespace Pays

lemma mono (h : Pays v b A) (bc : b ≤ c) : Pays v c A :=
  fun z hz => (h z hz).mono bc

lemma zero : Pays v b (0 : Matrix X Y (Laurent I)) := by
  intro z _
  rw [run_zero]
  exact .zero

lemma one : Pays v 0 (1 : Matrix Y Y (Laurent I)) := by
  intro z _
  rw [run_one]
  exact .one

lemma neg (h : Pays v b A) : Pays v b (-A) := by
  intro z hz
  rw [run_neg]
  exact (h z hz).neg

lemma submatrix {f : U → X} {g : V → Y}
    (h : Pays v b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    Pays v b (A.submatrix f g) :=
  fun z hz => (h z hz).submatrix hf hg

lemma add (h : Pays v b A) (k : Pays v b B) : Pays v (v.a + b) (A+B) := by
  intro z hz
  rw [run_add]
  exact (h z hz).add (k z hz)

lemma sub (h : Pays v b A) (k : Pays v b B) : Pays v (v.a + b) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {D : Matrix Y V (Laurent I)} (h : Pays v b A) (k : Pays v c D) :
    Pays v (b+c) (A * D) := by
  intro z hz
  rw [run_mul]
  exact (h z hz).mul (k z hz)

lemma kronecker {D : Matrix U V (Laurent I)} (h : Pays v b A) (k : Pays v c D) :
    Pays v (b+c) (A ⊗ₖ D) := by
  intro z hz
  rw [run_kronecker]
  exact (h z hz).kronecker (k z hz)

lemma shift (h : Pays v b A) (a : I → ℤ) : Pays v b ((single a 1 : Laurent I) • A) := by
  intro z hz
  rw [run_smul, eval_single, map_one, one_mul]
  rw [← zero_add b]
  exact (h z hz).smul (by simp [abv_powz_one v.abv hz])

lemma map_C {T : Matrix X Y ℂ} (h : MatrixHeight.LocalBound v b T) :
    Pays v b (T.map (C (I := I))) := by
  intro z _
  rw [run_map_C]
  exact h

end Pays

namespace Paid

lemma nonneg (h : Paid μ b A) : 0 ≤ b := MatrixHeight.MeanMajorant.nonneg h

lemma mono (h : Paid μ b A) (bc : b ≤ c) : Paid μ c A :=
  MatrixHeight.MeanMajorant.mono h bc

lemma zero : Paid μ 0 (0 : Matrix X Y (Laurent I)) :=
  MatrixHeight.MeanMajorant.zero fun _ => Pays.zero

lemma one : Paid μ 0 (1 : Matrix Y Y (Laurent I)) :=
  MatrixHeight.MeanMajorant.zero fun _ => Pays.one

lemma neg (h : Paid μ b A) : Paid μ b (-A) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.neg

lemma submatrix {f : U → X} {g : V → Y}
    (h : Paid μ b A) (hf : Function.Injective f) (hg : Function.Injective g) :
    Paid μ b (A.submatrix f g) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.submatrix hf hg

lemma add (h : Paid μ b A) (k : Paid μ c B) :
    Paid μ (1+(b+c)) (A+B) :=
  MatrixHeight.MeanMajorant.plus h k fun _ _ _ p q hp hq => (p.mono hp).add (q.mono hq)

lemma sub (h : Paid μ b A) (k : Paid μ c B) :
    Paid μ (1+(b+c)) (A-B) :=
  sub_eq_add_neg A B ▸ h.add k.neg

lemma mul {D : Matrix Y V (Laurent I)} (h : Paid μ b A) (k : Paid μ c D) :
    Paid μ (b+c) (A * D) :=
  MatrixHeight.MeanMajorant.add h k fun _ _ _ p q => p.mul q

lemma kronecker {D : Matrix U V (Laurent I)} (h : Paid μ b A) (k : Paid μ c D) :
    Paid μ (b+c) (A ⊗ₖ D) :=
  MatrixHeight.MeanMajorant.add h k fun _ _ _ p q => p.kronecker q

lemma shift (h : Paid μ b A) (a : I → ℤ) : Paid μ b ((single a 1 : Laurent I) • A) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => p.shift a

lemma map_C {T : Matrix X Y ℂ} (h : MatrixHeight.MeanBound μ b T) :
    Paid μ b (T.map (C (I := I))) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => Pays.map_C p

end Paid

section Polynomial

variable [DecidableEq I]

/-- Insert ordinary polynomial as a single-variable Laurent polynomial. -/
def poly (i : I) : Polynomial ℂ →+* Laurent I :=
  Polynomial.eval₂RingHom C (single (Pi.single i 1) 1)

lemma eval_poly (σ : ℂ →+* ℂ) (z : I → ℂˣ) (i : I) (f : Polynomial ℂ) :
    eval σ z (poly i f) = f.eval₂ σ (z i) := by
  have e : (eval σ z).comp C = σ := by ext; exact eval_C _ _ _
  simp [poly, Polynomial.hom_eval₂, e, eval_single, powz_single]

lemma Pays.poly {T : Matrix X Y (Polynomial ℂ)} {d : ℕ}
    (h : MatrixHeight.LocalPolyBound v d b T) (i : I) : Pays v b (T.map (poly i)) := by
  intro z hz
  convert h.eval _ (hz i).le using 1
  ext
  exact (eval_poly _ _ _ _).trans Polynomial.eval₂_id

lemma Paid.poly {T : Matrix X Y (Polynomial ℂ)} {d : ℕ}
    (h : MatrixHeight.MeanPolyBound μ d b T) (i : I) : Paid μ b (T.map (poly i)) :=
  MatrixHeight.MeanMajorant.imp h fun _ _ p => Pays.poly p i

end Polynomial

open scoped Classical in
/-- Symmetric exponent box. -/
def box (I : Type) [Fintype I] (d : ℕ) : Finset (I → ℤ) :=
  Fintype.piFinset fun _ => Finset.Icc (-(d:ℤ)) (d:ℤ)

lemma mem_box {a : I → ℤ} {d : ℕ} : a ∈ box I d ↔ ∀ i, (a i).natAbs ≤ d := by
  simp [box]
  exact forall_congr' fun i => by omega

lemma card_box (I : Type) [Fintype I] (d : ℕ) :
    (box I d).card = (2*d + 1) ^ Fintype.card I := by
  simp [box, Fintype.card_piFinset]
  congr 1
  omega

lemma prod_support_in_box {ι : Type*} {f : ι → Laurent I} {s : Finset ι} {d : ℕ}
    (h : ∀ i ∈ s, (f i).coeff.support ⊆ box I d) :
    (∏ i ∈ s, f i).coeff.support ⊆ box I (s.card * d) := by
  intro a ha
  rw [mem_box]
  intro j
  have cp := sup_support_coeff_finsetProd_le (degb := fun a => (a j).natAbs)
    (by simp) (fun _ _ => Int.natAbs_add_le ..) s f
  apply (Finset.le_sup (f := fun a => (a j).natAbs) ha).trans (cp.trans ?_)
  calc
    _ ≤ ∑ _i ∈ s, d := Finset.sum_le_sum fun i hi =>
      Finset.sup_le fun _ ha => mem_box.mp (h i hi ha) j
    _ = _ := by simp

lemma exists_box_family {ι : Type*} [Finite ι] (f : ι → Laurent I) :
    ∃ d : ℕ, ∀ i, (f i).coeff.support ⊆ box I d := by
  let _ := Fintype.ofFinite ι
  refine ⟨Finset.univ.sup fun i => (f i).coeff.support.sup fun a =>
    Finset.univ.sup fun j => (a j).natAbs, fun i a ha => mem_box.mpr fun j => ?_⟩
  exact Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le ha
    (Finset.le_sup (f := fun j => (a j).natAbs) (Finset.mem_univ j)))

lemma box_mono {d e : ℕ} (h : d ≤ e) : box I d ⊆ box I e :=
  fun _ hx => mem_box.mpr fun i => (mem_box.mp hx i).trans h

end Laurent
end OAI.NumberTheory.Transcendence.PadicSchanuel
