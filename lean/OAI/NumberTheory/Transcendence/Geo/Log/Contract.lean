module

public import OAI.NumberTheory.Transcendence.Geo.Log.Forms
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction

/-!
# Calculus of contractions

Contraction, Lie derivative and evaluation of Diff forms on tuples of
vectors. A vector is represented by a linear functional on `D.Omega`.
Evaluation on a list of n vectors depends only on the degree n component,
but like contraction we define it on total rings.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Diff

public section

variable {A : Type*} [CommRing A] {P : Prelog A} (D : Diff P)

/-- Interior product by a vector. -/
def contract : (D.Omega →ₗ[A] A) →ₗ[A] D.Forms →ₗ[A] D.Forms :=
  CliffordAlgebra.contractLeft (Q := 0)

variable (v w : D.Omega →ₗ[A] A)

@[simp] lemma contract_of (x) : D.contract v (D.of x) = 0 :=
  CliffordAlgebra.contractLeft_algebraMap 0 v x

@[simp] lemma contract_one : D.contract v 1 = 0 := by
  rw [← map_one D.of, contract_of]

@[simp] lemma contract_ι (x) : D.contract v (D.ι x) = D.of (v x) :=
  CliffordAlgebra.contractLeft_ι 0 v x

@[simp] lemma contract_Dx (x) : D.contract v (D.Dx x) = D.of (v (D.dx x)) :=
  D.contract_ι ..

@[simp] lemma contract_Dlog (x) : D.contract v (D.Dlog x) = D.of (v (D.dlog x)) :=
  D.contract_ι ..

lemma contract_ι_mul (m) (a : D.Forms) :
    D.contract v (D.ι m * a) = (v m) • a - D.ι m * D.contract v a :=
  CliffordAlgebra.contractLeft_ι_mul v m a

@[simp] lemma contract_contract (a) : D.contract v (D.contract v a) = 0 :=
  CliffordAlgebra.contractLeft_contractLeft v a

lemma contract_swap (a) : D.contract v (D.contract w a) = -D.contract w (D.contract v a) :=
  CliffordAlgebra.contractLeft_comm v w a

lemma contract_mul (a b) :
    D.contract v (a * b) =
      D.contract v a * b + D.cdga.sign a * D.contract v b := by
  induction a using D.forms_induction generalizing b with
  | of x => rw [sign_of, contract_of, zero_mul, zero_add, ← smul_def, ← smul_def, map_smul]
  | Dx x => rw [sign_Dx, ← ι_dx, contract_ι_mul, contract_ι, smul_def, neg_mul, sub_eq_add_neg]
  | Dlog x => rw [sign_Dlog, ← ι_dlog, contract_ι_mul, contract_ι, smul_def, neg_mul, sub_eq_add_neg]
  | mul _ _ h k => rw [mul_assoc, h, k, h, mul_add, add_mul, map_mul]; simp only [mul_assoc, add_assoc]
  | add _ _ h k => rw [add_mul, map_add, h, k, map_add, map_add, add_mul, add_mul, add_add_add_comm]

lemma contract_sign (a) :
    D.contract v (D.cdga.sign a) = -D.cdga.sign (D.contract v a) := by
  induction a using D.forms_induction with
  | of | Dx | Dlog => simp
  | mul _ _ h k => simp [contract_mul, h, k, add_comm]
  | add _ _ h k => simp [h, k, add_comm]

lemma contract_mem {a i} (ha : a ∈ D.cdga.deg i) :
    D.contract v a ∈ D.cdga.deg (i - 1) := by
  refine GA.Exterior.deg_induction ha ?_ ?_ ?_ ?_
  · intro; simp
  · intro x
    change D.contract v (D.of x) ∈ _
    simp
  · intro m i a ha ih
    change D.contract v (D.ι m * (show D.Forms from a)) ∈ _
    rw [contract_ι_mul, add_sub_cancel_right, smul_def]
    exact sub_mem
      (D.cdga.mul_mem_of_add_eq (zero_add i) (D.of_mem _) ha)
      (D.cdga.mul_mem_of_add_eq (show 1 + (i-1) = i by omega) (D.ι_mem _) ih)
  · intro i x y _ _ h k
    rw [map_add]
    exact add_mem h k

@[expose] def baseCoeff : D.Forms →ₐ[A] A :=
  ExteriorAlgebra.algebraMapInv

@[simp] lemma baseCoeff_of (x) : D.baseCoeff (D.of x) = x := D.baseCoeff.commutes x

@[simp] lemma baseCoeff_ι (x) : D.baseCoeff (D.ι x) = 0 := by
  change ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι A x) = 0
  simp [ExteriorAlgebra.algebraMapInv]

@[simp] lemma baseCoeff_Dx (x) : D.baseCoeff (D.Dx x) = 0 := D.baseCoeff_ι _
@[simp] lemma baseCoeff_Dlog (x) : D.baseCoeff (D.Dlog x) = 0 := D.baseCoeff_ι _

@[simp] lemma baseCoeff_d (a) : D.baseCoeff (D.cdga.d a) = 0 := by
  induction a using D.forms_induction with
  | of | Dx | Dlog => simp
  | mul _ _ h k => simp [CDGA.d_mul, h, k]
  | add _ _ h k => simp [h, k]

lemma baseCoeff_zero {a i} (ha : a ∈ D.cdga.deg i) (h : i ≠ 0) :
    D.baseCoeff a = 0 := by
  revert h
  refine GA.Exterior.deg_induction ha ?_ ?_ ?_ ?_
  · intro; simp
  · intro _ h; exact False.elim (h rfl)
  · intro m i a _ _ _
    change D.baseCoeff (D.ι m * (show D.Forms from a)) = 0
    simp
  · intro i x y _ _ h k hi
    rw [map_add, h hi, k hi, add_zero]

/-- Lie derivative by a vector. -/
@[expose] def lieD : D.Forms →+ D.Forms :=
  (D.contract v).toAddMonoidHom.comp D.cdga.d +
  D.cdga.d.comp (D.contract v).toAddMonoidHom

lemma lieD_apply (a) :
    D.lieD v a = D.contract v (D.cdga.d a) + D.cdga.d (D.contract v a) := rfl

lemma lieD_d (a) : D.lieD v (D.cdga.d a) = D.cdga.d (D.lieD v a) := by simp [lieD_apply]

@[simp] lemma lieD_of (x) :
    D.lieD v (D.of x) = D.of (v (D.dx x)) := by simp [lieD_apply]

@[simp] lemma lieD_Dx (x) :
    D.lieD v (D.Dx x) = D.Dx (v (D.dx x)) := by simp [lieD_apply]

@[simp] lemma lieD_Dlog (x) :
    D.lieD v (D.Dlog x) = D.Dx (v (D.dlog x)) := by simp [lieD_apply]

lemma lieD_mul (a b) :
    D.lieD v (a*b) = D.lieD v a * b + a * D.lieD v b := by
  simp only [lieD_apply, CDGA.d_mul, map_add, contract_mul, contract_sign, CDGA.d_sign,
    GA.sign_sign, add_mul, mul_add, neg_mul]
  abel

lemma lieD_sign (a) :
    D.lieD v (D.cdga.sign a) = D.cdga.sign (D.lieD v a) := by
  simp [lieD_apply, contract_sign, CDGA.d_sign]

lemma lieD_mem {a i} (ha : a ∈ D.cdga.deg i) : D.lieD v a ∈ D.cdga.deg i := by
  rw [lieD_apply]
  refine add_mem ?_ ?_
  · simpa using D.contract_mem v (D.cdga.d_mem ha)
  · simpa using D.cdga.d_mem (D.contract_mem v ha)

lemma baseCoeff_lieD (a) : D.baseCoeff (D.lieD v a) = v (D.dx (D.baseCoeff a)) := by
  induction a using D.forms_induction with
  | of | Dx | Dlog => simp
  | mul _ _ h k =>
    simp only [lieD_mul, map_add, map_mul, h, k, dx_mul, map_smul, smul_eq_mul]
    rw [add_comm, mul_comm (v _)]
  | add _ _ h k => simp [h,k]

structure BracketZero : Prop where
  dx (x : A) : v (D.dx (w (D.dx x))) = w (D.dx (v (D.dx x)))
  dlog (x : P.M) : v (D.dx (w (D.dlog x))) = w (D.dx (v (D.dlog x)))

variable {D v w} in
lemma BracketZero.of_dx (hu : ∀ x, IsUnit (P.α x))
    (h : ∀ x, v (D.dx (w (D.dx x))) = w (D.dx (v (D.dx x)))) : D.BracketZero v w := by
  refine ⟨h, fun x => (hu x).mul_left_cancel ?_⟩
  specialize h (P.α x)
  simp only [dx_α, map_smul, smul_eq_mul, dx_mul, map_add] at h
  exact add_right_cancel (h.trans (by congr 1; ac_rfl))

lemma lieD_contract (h : D.BracketZero v w) (a) :
    D.lieD v (D.contract w a) = D.contract w (D.lieD v a) := by
  induction a using D.forms_induction with
  | of => simp
  | Dx => simp [h.dx]
  | Dlog => simp [h.dlog]
  | mul _ _ h k =>
    simp only [contract_mul, lieD_mul, lieD_sign, map_add, h, k]
    rw [add_add_add_comm]
  | add _ _ h k => simp [h,k]

@[expose] def eval : List (D.Omega →ₗ[A] A) → D.Forms →ₗ[A] A
  | [] => D.baseCoeff.toLinearMap
  | x::l => (eval l).comp (D.contract x)

variable (l : List (D.Omega →ₗ[A] A))

@[simp] lemma eval_nil (a) : D.eval [] a = D.baseCoeff a := rfl

lemma eval_cons (a) : D.eval (v :: l) a = D.eval l (D.contract v a) := rfl

@[simp] lemma eval_of_mul (x a) :
    D.eval l (D.of x * a) = x * D.eval l a := by
  rw [← smul_def, map_smul, smul_eq_mul]

lemma eval_cons_add (a) :
    D.eval ((v+w)::l) a = D.eval (v::l) a + D.eval (w::l) a := by
  simp [eval_cons]

lemma eval_cons_smul (x : A) (a) :
    D.eval ((x • v)::l) a = x * D.eval (v::l) a := by
  simp [eval_cons]

lemma eval_swap (a) :
    D.eval (v::w::l) a = -D.eval (w::v::l) a := by
  simp only [eval_cons]
  rw [contract_swap, map_neg]

lemma eval_move (l') (a) :
    D.eval (v :: (l ++ l')) a = (-1)^l.length * D.eval (l ++ v :: l') a := by
  induction l generalizing a with
  | nil => simp
  | cons w l ih =>
    rw [List.cons_append, List.cons_append, D.eval_swap, eval_cons, eval_cons _ w (l ++ v::_),
      ih, List.length_cons, pow_succ', neg_one_mul, neg_mul]

lemma eval_ι_of_forall_zero (x : D.Omega) (h : ∀ y ∈ l, y x = 0) (a) :
    D.eval l (D.ι x * a) = 0 := by
  induction l generalizing a with
  | nil => simp
  | cons v l ih =>
    rw [List.forall_mem_cons] at h
    rw [eval_cons, contract_ι_mul, h.1, zero_smul, map_sub, map_zero, ih h.2, sub_zero]

lemma eval_cons_of_forall_zero (x : D.Omega) (h : ∀ y ∈ l, y x = 0) (a) :
    D.eval (v :: l) (D.ι x * a) = v x * D.eval l a := by
  rw [eval_cons, contract_ι_mul, map_sub, eval_ι_of_forall_zero _ _ _ h, sub_zero, map_smul,
    smul_eq_mul]

lemma eval_zero_of_mem {a i} (ha : a ∈ D.cdga.deg i) (hne : i ≠ l.length) :
    D.eval l a = 0 := by
  induction l generalizing a i with
  | nil => exact D.baseCoeff_zero ha hne
  | cons v l ih =>
    rw [List.length_cons] at hne
    exact ih (D.contract_mem v ha) (by omega)

lemma eval_lieD (h : ∀ y ∈ l, D.BracketZero v y) (a) :
    D.eval l (D.lieD v a) = v (D.dx (D.eval l a)) := by
  induction l generalizing a with
  | nil => exact D.baseCoeff_lieD v a
  | cons w l ih =>
    rw [List.forall_mem_cons] at h
    rw [eval_cons, eval_cons, ← D.lieD_contract v w h.1, ih h.2]

lemma eval_d_cons (h : ∀ y ∈ l, D.BracketZero v y) (a) :
    D.eval (v::l) (D.cdga.d a) =
      v (D.dx (D.eval l a)) - D.eval l (D.cdga.d (D.contract v a)) := by
  rw [← D.eval_lieD v l h, lieD_apply, map_add, add_sub_cancel_right, eval_cons]

namespace Allows

variable {D}
variable {B : Type*} [CommRing B] {Q : Prelog B} {E : Diff Q}
variable {f : A →+* B} {φ : P.Hom Q f}

lemma baseCoeff_map (h : D.Allows E φ) (a) :
    E.baseCoeff (h.map.f a) = f (D.baseCoeff a) := by
  induction a using D.forms_induction with
  | of | Dx | Dlog => simp
  | mul _ _ h k | add _ _ h k => simp [h,k]

/-- Related vector fields with scale z. -/
@[expose] def Related (h : D.Allows E φ) (z : B) (v : D.Omega →ₗ[A] A) (v' : E.Omega →ₗ[B] B) :
    Prop :=
  ∀ x, v' (h.omegaMap x) = z * f (v x)

lemma related_of_dx (h : D.Allows E φ) (hu : ∀ x, IsUnit (P.α x))
    {z : B} {v : D.Omega →ₗ[A] A} {v' : E.Omega →ₗ[B] B}
    (hx : ∀ x, v' (E.dx (f x)) = z * f (v (D.dx x))) : h.Related z v v' := by
  have hd (x) : v' (h.omegaMap (D.dx x)) = z * f (v (D.dx x)) := by rw [omegaMap_dx, hx]
  intro x
  induction x using omega_induction with
  | dx x => exact hd _
  | dlog x =>
    apply ((hu x).map f).mul_left_cancel
    specialize hd (P.α x)
    rw [dx_α, map_smulₛₗ, _root_.map_smul, _root_.map_smul, smul_eq_mul, smul_eq_mul, map_mul] at hd
    rw [hd, mul_left_comm]
  | add _ _ i k => rw [map_add, map_add, i, k, map_add, map_add, mul_add]
  | smul _ _ i =>
    rw [map_smulₛₗ, _root_.map_smul, _root_.map_smul, i, smul_eq_mul, smul_eq_mul, map_mul, mul_left_comm]

lemma contract_map (h : D.Allows E φ)
    {z : B} {v : D.Omega →ₗ[A] A} {v' : E.Omega →ₗ[B] B}
    (hv : h.Related z v v') (a) :
    E.contract v' (h.map.f a) = z • h.map.f (D.contract v a) := by
  have gen (x) : E.contract v' (h.map.f (D.ι x)) = z • h.map.f (D.contract v (D.ι x)) := by
    rw [map_ι, contract_ι, contract_ι, map_of, hv, map_mul, smul_def]
  induction a using D.forms_induction with
  | of => simp
  | Dx | Dlog => exact gen _
  | mul _ _ i k =>
    rw [map_mul, contract_mul, i, k, contract_mul, map_add, smul_add,
      map_mul, map_mul, h.map.map_sign, smul_mul_assoc, mul_smul_comm]
  | add _ _ i k => rw [map_add, map_add, i, k, map_add, map_add, smul_add]

lemma eval_map (h : D.Allows E φ) {z : B} {l l'}
    (hl : List.Forall₂ (h.Related z) l l') (a) :
    E.eval l' (h.map.f a) = z ^ l.length * f (D.eval l a) := by
  induction hl generalizing a with
  | nil => simp [baseCoeff_map]
  | cons hv _ ih =>
    rw [eval_cons, contract_map _ hv, _root_.map_smul, ih, eval_cons,
      smul_eq_mul, List.length_cons, pow_succ', mul_assoc]

end Allows

end

end OAI.NumberTheory.Transcendence.Diff
