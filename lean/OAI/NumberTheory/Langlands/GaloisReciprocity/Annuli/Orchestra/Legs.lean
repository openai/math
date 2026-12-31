module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Costume.Show

/-!
# Left and right actions by block tuples on tapes
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open OAI.LinearAlgebra.Langlands

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra

open Costume MatrixTape MatrixTape Matrix
variable {ι : Type}[Fintype ι][DecidableEq ι]{d : ι → ℕ}

variable {R S : Type}[CommRing R][CommRing S]

def hand (A : Blocks d R) : Matrix (Shape d) (Shape d) R :=
  LinearMap.toMatrix' (MatrixTape.left A)

def foot (A : Blocks d R) : Matrix (Shape d) (Shape d) R :=
  LinearMap.toMatrix' (MatrixTape.right A)

variable (A B : Blocks d R)

lemma hand_vec (x) : hand A *ᵥ x = MatrixTape.left A x :=
  LinearMap.toMatrix'_mulVec _ _

lemma foot_vec (x) : foot A *ᵥ x = MatrixTape.right A x :=
  LinearMap.toMatrix'_mulVec _ _

lemma hand_here (i k l m n) :
    hand A ⟨i, k, l⟩ ⟨i, m, n⟩ = if l = n then A i k m else 0 := by
  rw [hand, LinearMap.toMatrix'_apply]
  change (A i * unflat (d := d) (Pi.single ⟨i, m, n⟩ (1 : R)) i) k l = _
  by_cases h : l = n <;> simp [mul_apply, Pi.single_apply, h]

lemma hand_far {i j} (e : i ≠ j) (k l m n) :
    hand A ⟨i, k, l⟩ ⟨j, m, n⟩ = 0 := by
  rw [hand, LinearMap.toMatrix'_apply]
  change (A i * unflat (d := d) (Pi.single ⟨j, m, n⟩ (1 : R)) i) k l = 0
  simp [mul_apply, e]

lemma hand_mul (C : Blocks d R) (e : ∀ i, A i * B i = C i) :
    hand A * hand B = hand C := by
  rw [← show A * B = C from funext e]
  exact ext_of_mulVec_single (fun i => by rw [← mulVec_mulVec, hand_vec, hand_vec,
     hand_vec, MatrixTape.left_mul])

lemma hand_one : hand (1 : Blocks d R) = 1 :=
  ext_of_mulVec_single fun _ => by rw [hand_vec, MatrixTape.left_one, one_mulVec]

lemma foot_mul (C : Blocks d R) (e : ∀ i, B i * A i = C i) :
    foot A * foot B = foot C := by
  rw [← show B * A = C from funext e]
  exact ext_of_mulVec_single (fun i => by rw [← mulVec_mulVec, foot_vec, foot_vec,
     foot_vec, MatrixTape.right_mul])

lemma foot_one : foot (1 : Blocks d R) = 1 :=
  ext_of_mulVec_single fun _ => by rw [foot_vec, MatrixTape.right_one, one_mulVec]

lemma hand_map (f : R → S) (h : f 0 = 0) (C : Blocks d S) (e : ∀ i, (A i).map f = C i) :
    (hand A).map f = hand C := by
  refine Matrix.ext ?_
  rintro ⟨i, k, l⟩ ⟨j, m, n⟩
  rw [map_apply]
  by_cases v : i = j
  · subst j
    rw [hand_here, hand_here, ← e]
    split
    · rfl
    exact h
  · rw [hand_far A v, hand_far C v, h]

lemma hand_smul (x : R) : x • hand A = hand (fun i => x • A i) :=
  hand_map A (fun a => x • a) (smul_zero _) _ (fun _ => rfl)

lemma hand_neg : -(hand A) = hand (fun i => -A i) :=
  hand_map A Neg.neg (neg_zero) _ (fun _ => rfl)

lemma hand_scalar (x : R) : hand (d := d) (R := R) (fun _ => x • 1) = x • 1 := by
  rw [← hand_one, hand_smul]; rfl

lemma hand_diag (w : ∀ i, Fin (d i) → R) :
    hand (fun i => diagonal (w i)) = diagonal (rowWeight w) := by
  refine Matrix.ext ?_
  rintro ⟨i, k, l⟩ ⟨j, m, n⟩
  by_cases e : i = j
  · subst j
    rw [hand_here]
    by_cases s : k = m <;> by_cases t : l = n <;> simp [s, t, rowWeight]
  · rw [hand_far _ e]
    simp [e]

abbrev Loop (d : ι → ℕ) (R : Type)[CommRing R] :=
  ∀ i, Change (Fin (d i)) R
def handU (U : Loop d R) : Change (Shape d) R where
  val := hand (fun i => (U i).val)
  inv := hand (fun i => (U i)⁻¹.val)
  val_inv := (hand_mul _ _ 1 fun i => (U i).mul_inv).trans hand_one
  inv_val := (hand_mul _ _ 1 fun i => (U i).inv_mul).trans hand_one

def footU (U : Loop d R) : Change (Shape d) R where
  val := foot (fun i => (U i).val)
  inv := foot (fun i => (U i)⁻¹.val)
  val_inv := (foot_mul _ _ 1 fun i => (U i).inv_mul).trans foot_one
  inv_val := (foot_mul _ _ 1 fun i => (U i).mul_inv).trans foot_one

private lemma foot_zero {W : Type} (w : ∀ i, Fin (d i) → W) (a b)
    (h : rowWeight w a ≠ rowWeight w b) :
    foot A a b = 0 := by
  rcases a with ⟨i, k, l⟩
  rw [foot, LinearMap.toMatrix'_apply]
  change (unflat (d := d) (Pi.single b (1 : R)) i * A i) k l = 0
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro n _
  rw [unflat_apply, Pi.single_eq_of_ne (show (⟨i, k, n⟩ : Shape d) ≠ b from
      fun e => h (by rw [← e]; rfl)), zero_mul]

lemma foot_block (U : Loop d R) {W : Type} (w : ∀ i, Fin (d i) → W) :
    Block (rowWeight w) (footU U) := ⟨foot_zero _ _, foot_zero _ _⟩

def duet (U : Loop d R) := handU U * (footU U)⁻¹

variable (U : Loop d R)

lemma duet_vec (x) :
    (duet U).val *ᵥ x = MatrixTape.left (fun i => (U i).val)
       (MatrixTape.right (fun i => (U i)⁻¹.val) x) := by
  change (hand _ * foot _) *ᵥ _ = _
  rw [← mulVec_mulVec, hand_vec, foot_vec]

lemma duet_col (α : ι → R) : (duet U).val *ᵥ col α 1 = col α 1 := by
  rw [duet_vec, right_col, left_col, _root_.one_mul]
  congr 1
  exact funext fun i => (U i).mul_inv

lemma duet_row (β : ι → R) : row β 1 ᵥ* (duet U).val = row β 1 := by
  funext i
  have h : row β 1 ⬝ᵥ ((duet U).val *ᵥ Pi.single i 1) = row β 1 ⬝ᵥ Pi.single i 1 := by
    rw [duet_vec, row_dotProduct_left, row_dotProduct_right, _root_.one_mul]
    congr 2
    exact funext fun j => (U j).inv_mul
  rwa [dotProduct_mulVec, dotProduct_single, dotProduct_single, _root_.mul_one, _root_.mul_one] at h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.Orchestra
