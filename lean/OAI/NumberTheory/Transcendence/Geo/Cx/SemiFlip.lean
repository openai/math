module

public import OAI.NumberTheory.Transcendence.Geo.Cx.SemiBase
import Mathlib.Tactic.Abel
import Mathlib.Order.Fin.Tuple

/-!
# Symmetry of Alexander–Whitney

A universal chain homotopy (`alt_aw_flip`). It is presented
combinatorially like `alt_aw`, using only test functions on pairs of
faces; one can plug in cochains, etc., without a tensor complex.
It uses only cofaces, not codegeneracies.

We solve on a universal simplex using the contraction in the first
factor. Indeed AW minus its flip vanishes after augmentation in the
first factor. Inductively subtract H d; the result (`residual`)
is a cycle still killed by the first augmentation. We apply the first
contraction to get H.

This file also gives the elementary contraction for cochains on a single
semisimplex (`coneEval`).
-/

noncomputable section
open Simplicial SemiSimplexCategory CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cx.Semi

variable {a b n : ℕ} {A B : Type*} [AddCommGroup A] [AddCommGroup B]

public section

/-- Prepend the first vertex. -/
def prepend (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) (h : 0 < homEquiv f 0) : ⦋a+1⦌ₛ ⟶ ⦋n⦌ₛ :=
  homEquiv.symm (.ofStrictMono (Fin.cons 0 (homEquiv f)) (by
    exact StrictMono.vecCons (homEquiv f).strictMono h))

@[simp] lemma prepend_zero (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) (h) :
    homEquiv (prepend f h) 0 = 0 := by
  rw [prepend, Equiv.apply_symm_apply]; rfl

@[simp] lemma prepend_succ (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) (h) (i : Fin (a+1)) :
    homEquiv (prepend f h) i.succ = homEquiv f i := by
  rw [prepend, Equiv.apply_symm_apply]; rfl

@[simp] lemma δ_zero_prepend (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) (h) :
    δ 0 ≫ prepend f h = f := by ext; simp

lemma δ_succ_prepend (f : ⦋a+1⦌ₛ ⟶ ⦋n⦌ₛ) (h) (i : Fin (a+2)) (h') :
    δ i.succ ≫ prepend f h = prepend (δ i ≫ f) h' := by
  ext j
  cases j using Fin.cases <;> simp

/-- Evaluation on the cone from vertex 0, taken as zero when degenerate. -/
@[expose]
def coneEval (f : ⦋a⦌ₛ ⟶ ⦋n⦌ₛ) (φ : (⦋a+1⦌ₛ ⟶ ⦋n⦌ₛ) → A) : A :=
  if h : 0 < homEquiv f 0 then φ (prepend f h) else 0

lemma coneEval_base (f : ⦋0⦌ₛ ⟶ ⦋n⦌ₛ) (φ : (⦋0⦌ₛ ⟶ ⦋n⦌ₛ) → A) :
    coneEval f (fun g => alt (fun i => φ (δ i ≫ g))) = φ f - φ (vertex 0) := by
  rcases (Fin.zero_le (homEquiv f 0)).eq_or_lt with h|h
  · rw [coneEval, dite_eq_right (not_lt_of_ge h.symm.le)]
    have : f = vertex 0 := by
      ext j
      rw [@Subsingleton.elim (Fin 1) _ j 0, homEquiv_vertex, ← h]
    rw [this, sub_self]
  · have : δ 1 ≫ prepend f h = vertex 0 := by
      ext j
      rw [@Subsingleton.elim (Fin 1) _ j 0]
      simp
    rw [coneEval, dite_eq_left h, alt_succ]
    simp [alt, this]

lemma coneEval_boundary (f : ⦋a+1⦌ₛ ⟶ ⦋n⦌ₛ) (φ : (⦋a+1⦌ₛ ⟶ ⦋n⦌ₛ) → A) :
    coneEval f (fun g => alt (fun i => φ (δ i ≫ g))) +
      alt (fun i => coneEval (δ i ≫ f) φ) =
    φ f := by
  rcases (Fin.zero_le (homEquiv f 0)).eq_or_lt with h|h
  · rw [coneEval, dite_eq_right (not_lt_of_ge h.symm.le), zero_add, alt_succ]
    have h' : 0 < homEquiv (δ 0 ≫ f) 0 := by
      rw [h]
      simp
    have eq : prepend (δ 0 ≫ f) h' = f := by ext j; cases j using Fin.cases <;> simp [← h]
    rw [coneEval, dite_eq_left h', eq]
    simp [coneEval, ← h]
  · have h' (i : Fin (a+2)) : 0 < homEquiv (δ i ≫ f) 0 := by
      apply h.trans_le; simp
    rw [coneEval, dite_eq_left h, alt_succ, δ_zero_prepend]
    simp only [δ_succ_prepend f h _ (h' _), coneEval, dite_eq_left (h' _), sub_add_cancel]

end

namespace Flip

abbrev Test (a b n : ℕ) (A : Type*) := (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A

def left (φ : Test a b n A) : Test (a+1) b n A :=
  fun f g => alt fun i => φ (δ i ≫ f) g

def right (φ : Test a b n A) : Test a (b+1) n A :=
  fun f g => alt fun i => φ f (δ i ≫ g)

def cut (φ : Test a b (n+1) A) (i : Fin (n+2)) : Test a b n A :=
  fun f g => φ (f ≫ δ i) (g ≫ δ i)

def contract (φ : Test (a+1) b n A) : Test a b n A :=
  fun f g => coneEval f (fun f' => φ f' g)


lemma cut_left (φ : Test a b (n+1) A) (i : Fin (n+2)) :
    cut (left φ) i = left (cut φ i) := by ext; simp [cut, left]
lemma cut_right (φ : Test a b (n+1) A) (i : Fin (n+2)) :
    cut (right φ) i = right (cut φ i) := by ext; simp [cut, right]
lemma contract_right (φ : Test (a+1) b n A) :
    contract (right φ) = right (contract φ) := by
  ext f
  by_cases h : 0 < homEquiv f 0 <;> simp [right, contract, coneEval, h]
lemma contract_left (φ : Test (a+1) b n A) :
    contract (left φ) + left (contract φ) = φ := by
  ext f g; exact coneEval_boundary f (fun f' => φ f' g)

def diff (h : a+b=n) (φ : Test a b n A) : A :=
  φ (front h) (back h) - sign ((a:ℤ)*b) •
    φ (back ((Nat.add_comm b a).trans h)) (front ((Nat.add_comm b a).trans h))

lemma diff_cut (h : a+b=n) (φ : Test a b (n+1) A) :
    alt (fun i => diff h (cut φ i)) =
      diff (by omega) (left φ) + sign a • diff (by omega) (right φ) := by
  unfold diff cut left right
  rw [alt_sub, alt_smul, alt_aw h (by omega) (by omega),
    alt_aw ((Nat.add_comm b a).trans h) (by omega) (by omega) (fun g f => φ f g)]
  simp [smul_add, smul_sub, add_mul, mul_add, sign_add, mul_smul, smul_comm (sign a) (sign ((a:ℤ)*b))]
  abel

abbrev Family (n : ℕ) (A : Type*) :=
  ∀ {a b}, a+b=n → Test a b n A → A

def fill (w : Family n A) (h : a+b=n+1) (φ : Test a b n A) : A :=
  match a, h, φ with
  | 0, _, _ => 0
  | a+1, _, φ => w (by omega) (contract φ)

lemma fill_zero (w : Family n A) (h : 0+b=n+1) (φ : Test 0 b n A) :
    fill w h φ = 0 := rfl
lemma fill_succ (w : Family n A) (h : a+1+b=n+1) (φ : Test (a+1) b n A) :
    fill w h φ = w (by omega) (contract φ) := rfl

def residual : (n : ℕ) → Family n A
  | 0 => fun h φ => diff h φ
  | n+1 => fun h φ => diff h φ - alt fun i => fill (residual n) h (cut φ i)

lemma map_residual {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (l : F) (h : a+b=n) (φ : Test a b n A) :
    l (residual n h φ) = residual n h (fun f g => l (φ f g)) := by
  induction n generalizing a b with
  | zero => simp only [residual, diff, map_sub, map_zsmul]
  | succ n ih =>
    simp only [residual, diff, map_sub, map_zsmul, map_alt]
    congr 1
    refine alt_congr fun i => ?_
    cases a with
    | zero => simp [fill_zero]
    | succ a =>
      rw [fill_succ, fill_succ, ih]
      congr 1; ext f g
      simp only [contract, coneEval, cut]
      split <;> simp

lemma residual_add (h : a+b=n) (φ ψ : Test a b n A) :
    residual n h (φ+ψ) = residual n h φ + residual n h ψ := by
  let pair : Test a b n (A × A) := fun f g => (φ f g, ψ f g)
  calc
    _ = (AddMonoidHom.fst A A + AddMonoidHom.snd A A) (residual n h pair) :=
      (map_residual _ h pair).symm
    _ = _ := by rw [AddMonoidHom.add_apply, map_residual, map_residual]; rfl

lemma residual_const (h : 0+b=n) (φ : (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A) :
    residual n h (fun _ g => φ g) = 0 := by
  obtain rfl := (Nat.zero_add b).symm.trans h
  cases b <;> simp [residual, diff, fill_zero]

end Flip

open Flip

public section

/-- Universal homotopy between AW and its flip, tested in bidegree (a,b). -/
def shff (h : a+b=n+1) (φ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A) : A :=
  fill (residual n) h φ

lemma shff_congr (h : a+b=n+1) {φ ψ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A}
    (h' : ∀ f g, φ f g = ψ f g) : shff h φ = shff h ψ :=
  congrArg _ (by ext; apply h')

@[simp] lemma map_shff {F : Type*} [FunLike F A B] [AddMonoidHomClass F A B]
    (l : F) (h : a+b=n+1) (φ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A) :
    l (shff h φ) = shff h (fun f g => l (φ f g)) := by
  unfold shff
  cases a with
  | zero => simp [fill_zero]
  | succ a =>
    rw [fill_succ, fill_succ, map_residual]
    congr 1; ext f g
    simp only [contract, coneEval]
    split <;> simp

lemma shff_add (h : a+b=n+1) (φ ψ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A) :
    shff h (fun f g => φ f g + ψ f g) = shff h φ + shff h ψ := by
  cases a with
  | zero => simp [shff, fill_zero]
  | succ a =>
    simp only [shff, fill_succ]
    rw [← residual_add]
    congr 1; ext f g
    simp only [Pi.add_apply, contract, coneEval]
    split <;> simp

@[simp] lemma shff_zero (h : a+b=n+1) :
    shff h (fun _ _ => (0 : A)) = 0 :=
  (map_shff (0 : A →+ A) h (fun _ _ => 0)).symm

lemma shff_neg (h : a+b=n+1) (φ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A) :
    shff h (fun f g => -φ f g) = -shff h φ :=
  (map_shff (-AddMonoidHom.id A) h φ).symm

lemma shff_smul {R : Type*} [DistribSMul R A] (r : R) (h : a+b=n+1)
    (φ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A) :
    shff h (fun f g => r • φ f g) = r • shff h φ :=
  (map_shff (DistribSMul.toAddMonoidHom _ r) h φ).symm

@[simp] lemma shff_zero_left (h : 0+b=n+1)
    (φ : (⦋0⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → A) : shff h φ = 0 :=
  fill_zero _ h φ

@[simp] lemma shff_zero_right (h : a+0=n+1)
    (φ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋0⦌ₛ ⟶ ⦋n⦌ₛ) → A) : shff h φ = 0 :=
  (shff_congr h (ψ := fun _ _ => 0) fun f _ => by have := le_of_hom f; omega).trans (shff_zero h)

lemma shff_alt {m : ℕ} (h : a+b=n+1)
    (φ : (⦋a⦌ₛ ⟶ ⦋n⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n⦌ₛ) → Fin m → A) :
    shff h (fun f g => alt (φ f g)) =
      alt (fun i => shff h (fun f g => φ f g i)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [alt_succ]
    conv => lhs; arg 2; ext; ext; rw [alt_succ]
    rw [← ih (fun f g i => φ f g i.succ)]
    simp only [sub_eq_add_neg, shff_add, shff_neg]

end


namespace Flip

lemma residual_succ (h : a+b=n+1) (φ : Test a b (n+1) A) :
    residual _ h φ = diff h φ - alt fun i => shff h (cut φ i) := by
  rw [residual]; rfl

lemma shff_succ (h : a+1+b=n+1) (φ : Test (a+1) b n A) :
    shff h φ = residual n (by omega) (contract φ) :=
  fill_succ _ h φ

lemma residual_cut (h : a+b=n) (φ : Test a b (n+1) A) :
    alt (fun i => residual n h (cut φ i)) =
      alt (fun i => diff h (cut φ i)) := by
  cases n with
  | zero => simp only [residual]
  | succ n =>
    simp only [residual_succ, alt_sub]
    rw [alt_alt, sub_zero]
    intro i j hij
    apply shff_congr
    intro f g
    simp only [cut, Category.assoc, δ_comp_δ hij]

lemma solve_base (h : 0+b=n) (φ : Test 0 b n A) :
    shff (by omega) (left φ) = residual n h φ := by
  rw [shff_succ]
  let ψ (g) := φ (vertex 0) g
  have : contract (left φ) + (fun _ g => ψ g) = φ := by
    ext f g
    exact (congrArg (· + ψ g) (coneEval_base f (fun f => φ f g))).trans (sub_add_cancel ..)
  exact calc
    _ = residual n h (contract (left φ) + fun _ g => ψ g) := by
      rw [residual_add, residual_const, add_zero]
    _ = _ := by rw [this]

lemma solve (h : a+b=n) (φ : Test a b n A) :
    shff (by omega) (left φ) + sign a • shff (by omega) (right φ) =
      residual n h φ := by
  induction n generalizing a b with
  | zero =>
    obtain rfl : a = 0 := by omega
    rw [solve_base h, shff_zero_left, smul_zero, add_zero]
  | succ n ih =>
    cases a with
    | zero => rw [solve_base h, shff_zero_left, smul_zero, add_zero]
    | succ a =>
      have h' : a+b=n := by omega
      have closed (ψ : Test a b (n+1) A) :
          residual _ h (left ψ) + sign a • residual _ (by omega) (right ψ) = 0 := by
        rw [residual_succ, residual_succ, smul_sub, sub_add_sub_comm, ← diff_cut h',
          ← alt_smul, ← alt_add, ← residual_cut]
        simp only [cut_left, cut_right, ih h', sub_self]
      rw [shff_succ, shff_succ, contract_right, Nat.cast_succ, sign_add_one, neg_smul,
        ← eq_neg_of_add_eq_zero_left (closed (contract φ)), ← residual_add, contract_left]

end Flip

public section

/-- Chain homotopy between Alexander–Whitney and its flip. Here `φ` is
an arbitrary test function in one bidegree; `alt` denotes alternating
sum. This displays the homotopy equation on simplices in dimension ≥1;
in dimension zero both sides are zero. -/
theorem alt_aw_flip (h : a+b=n+1)
    (φ : (⦋a⦌ₛ ⟶ ⦋n+1⦌ₛ) → (⦋b⦌ₛ ⟶ ⦋n+1⦌ₛ) → A) :
    φ (front h) (back h) -
      sign ((a:ℤ)*b) • φ (back ((Nat.add_comm b a).trans h)) (front ((Nat.add_comm b a).trans h)) =
    alt (fun i => shff h (fun f g => φ (f ≫ δ i) (g ≫ δ i))) +
      shff (by omega) (fun f g => alt fun i => φ (δ i ≫ f) g) +
      sign a • shff (by omega) (fun f g => alt fun i => φ f (δ i ≫ g)) := by
  rw [add_assoc]
  change diff h φ = alt (fun i => shff h (cut φ i)) +
    (shff _ (left φ) + sign a • shff _ (right φ))
  rw [solve h, residual_succ, add_sub_cancel]

end
end OAI.NumberTheory.Transcendence.Cx.Semi
