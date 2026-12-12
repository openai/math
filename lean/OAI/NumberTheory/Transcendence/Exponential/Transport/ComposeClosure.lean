module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Drive
import OAI.NumberTheory.Transcendence.Exponential.Transport.ComposeCombine

/-!
# Closure of paired drives

Trivial pairs, binary sum, binary tensor. These are all the operations needed beside
the primitive letters. The main checks are `excites`. For the direct sum we add the
opposite degree to the weights on each side, permitting an extra dilation factor on
the large-step seeds.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Matrix Groups MatrixApprox Filter
open scoped Kronecker


variable {K : IntermediateField ℚ ℂ} {p : ℕ} [Fact p.Prime] {ℓ : Nat.Primes}

variable {J₁ J₂ J Y : Type}
variable [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂]
variable [DecidableEq J] [Fintype J] [DecidableEq Y] [Fintype Y]

variable {R₁ : Pair K p J₁} {R₂ : Pair K p J₂} {R : Pair K p J}

variable {S : Scale ℓ}
variable {wt₁ : J₁ → ℕ} {wt₂ : J₂ → ℕ} {wt : J → ℕ}
variable {c₁ c₂ d₁ d₂ d : ℕ}
variable {cmd₁ cmd₂ : Type}
variable {ρ : qbar →+* ℂ_[p]}


variable {ι₁ ι₂ : Type}
variable [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂]
variable {π₁ : Matrix ι₁ J₁ ℤ} {π₂ : Matrix ι₂ J₂ ℤ}

variable {X₁ : Pair K p ι₁} {X₂ : Pair K p ι₂}
variable {g₁ : cmd₁ → GL J₁ ℤ} {g₂ : cmd₂ → GL J₂ ℤ}

namespace ComposeTensor

variable (R₁ R₂) in
def fusion : Fusion R₁ R₂ (R₁.tens R₂) where
  op m n := m ⊗ₖ n
  op_one _ := one_kronecker_one
  op_mul _ _ _ _ := mul_kronecker_mul ..
  natural f m n := by ext; simp [kroneckerMap_apply]
  entries₁ m i j := by
    rw [kroneckerMap_apply, Matrix.one_apply]
    split
    · exact .inr (.inr ⟨_, _, mul_one _⟩)
    · exact .inl (mul_zero _)
  entries₂ m i j := by
    rw [kroneckerMap_apply, Matrix.one_apply]
    split
    · exact .inr (.inr ⟨_, _, one_mul _⟩)
    · exact .inl (zero_mul _)
  op_left := rfl
  op_right := rfl
  op_tr := rfl
  op_pass ℓ δ σ := by rw [Pair.tens_pass]; rfl

omit [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂] in
lemma cast_mat (A : Type) [CommRing A] :
    imat A (π₁ ⊗ₖ π₂) = imat A π₁ ⊗ₖ imat A π₂ := by
  ext; simp [imat, kroneckerMap_apply]

lemma projects (h₁ : Projects R₁ X₁ π₁ ℓ) (h₂ : Projects R₂ X₂ π₂ ℓ) :
    Projects (R₁.tens R₂) (X₁.tens X₂) (π₁ ⊗ₖ π₂) ℓ where
  left := by simp [cast_mat, glTens_val, ← mul_kronecker_mul, h₁.left, h₂.left]
  right := by simp [cast_mat, glTens_val, ← mul_kronecker_mul, h₁.right, h₂.right]
  tr := by simp [cast_mat, glTens_val, ← mul_kronecker_mul, h₁.tr, h₂.tr]
  pass δ σ := by simp [cast_mat, glTens_val, ← mul_kronecker_mul, h₁.pass, h₂.pass]

omit [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂] in
lemma cast_vec (A : Type) [CommRing A] (x : J₁ → ℤ) (y : J₂ → ℤ) :
    ivec A (vecTensor x y) = vecTensor (ivec A x) (ivec A y) := by
  ext; simp [ivec, vecTensor_apply]

lemma fixed {x : J₁ → ℤ} {y : J₂ → ℤ} (hx : Fixed R₁ ℓ x) (hy : Fixed R₂ ℓ y) :
    Fixed (R₁.tens R₂) ℓ (vecTensor x y) where
  left := by simp [cast_vec, glTens_val, kronecker_mulVec_vecTensor, hx.left, hy.left]
  right := by simp [cast_vec, glTens_val, kronecker_mulVec_vecTensor, hx.right, hy.right]
  tr := by simp [cast_vec, glTens_val, kronecker_mulVec_vecTensor, hx.tr, hy.tr]
  pass δ σ := by simp [cast_vec, glTens_val, kronecker_mulVec_vecTensor, hx.pass, hy.pass]

def weight (wt₁ : J₁ → ℕ) (wt₂ : J₂ → ℕ) (j : J₁ × J₂) : ℕ :=
  wt₁ j.1 + wt₂ j.2

open Fusion (cost)

omit [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂] in
lemma boxBound (S : Scale ℓ) (i : J₁ × J₂) {a b : ℕ}
    (ha : a ≤ S.s ^ c₁ * S.M ^ wt₁ i.1) (hb : b ≤ S.s ^ c₂ * S.M ^ wt₂ i.2) :
    a * b ≤ S.s ^ cost c₁ c₂ * S.M ^ weight wt₁ wt₂ i := by
  apply (Nat.mul_le_mul ha hb).trans
  rw [mul_mul_mul_comm, ← pow_add, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right S.s_pos (Nat.le_add_right ..))

omit [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂] in
lemma boxMat {m n} (hm : S.MatInBox wt₁ c₁ m) (hn : S.MatInBox wt₂ c₂ n) :
    S.MatInBox (weight wt₁ wt₂) (cost c₁ c₂) (m ⊗ₖ n) := by
  intro i j
  rw [kroneckerMap_apply, Int.natAbs_mul, weight, pow_add, mul_mul_mul_comm]
  exact boxBound _ i (hm ..) (hn ..)

lemma boxOp : (fusion R₁ R₂).BoxOp wt₁ wt₂ (weight wt₁ wt₂) := by
  intro ℓ S c₁ c₂ g₁ g₂ h₁ h₂
  exact ⟨boxMat h₁.1 h₂.1, boxMat h₁.2 h₂.2⟩

omit [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂] in
lemma can {x y}
    (hx : CanExcite R₁ S π₁ wt₁ c₁ g₁ x)
    (hy : CanExcite R₂ S π₂ wt₂ c₂ g₂ y) :
    CanExcite (R₁.tens R₂) S (π₁ ⊗ₖ π₂) (weight wt₁ wt₂) (cost c₁ c₂)
      ((fusion R₁ R₂).join g₁ g₂) (vecTensor x y) := by
  obtain ⟨t, _, ht, e, he, he', w, hw, hx⟩ := hx
  obtain ⟨u, _, hu, f, hf, hf', v, hv, hy⟩ := hy
  refine ⟨t × u, inferInstance, ?_, fun i => vecTensor (e i.1) (f i.2),
    fun i => fixed (he _) (hf _), ?_,
    fun i => (w i.1).map Sum.inl ++ (v i.2).map Sum.inr, ?_, ?_⟩
  · rw [Fintype.card_prod]
    exact (Nat.mul_le_mul ht hu).trans (Nat.le_add_left ..)
  · intro i j
    dsimp only
    rw [vecTensor_apply, Int.natAbs_mul]
    exact boxBound S j (he' ..) (hf' ..)
  · intro i
    rw [List.length_append, List.length_map, List.length_map]
    exact (Nat.add_le_add (hw _) (hv _)).trans (Nat.le_add_right ..)
  · have hm (m : GL J₁ ℤ) (n : GL J₂ ℤ) :
        ((fusion R₁ R₂).gl m n).val = m.val ⊗ₖ n.val := rfl
    rw [Fintype.sum_prod_type, ← hx, ← hy, map_sum vecTensor, LinearMap.sum_apply]
    simp only [Fusion.word_join, hm, kronecker_mulVec_vecTensor, map_sum]

omit [Fintype ι₁] [Fintype ι₂] in
lemma excites
    (h₁ : Excites R₁ S π₁ wt₁ d₁ c₁ g₁)
    (h₂ : Excites R₂ S π₂ wt₂ d₂ c₂ g₂) :
    Excites (R₁.tens R₂) S (π₁ ⊗ₖ π₂) (weight wt₁ wt₂) (d₁ + d₂) (cost c₁ c₂)
      ((fusion R₁ R₂).join g₁ g₂) where
  low := by
    rintro ⟨i,j⟩
    simpa only [vecTensor_single_single, one_mul] using can (h₁.low i) (h₂.low j)
  high := by
    rintro ⟨i,j⟩
    simpa only [vecTensor_single_single, pow_add] using can (h₁.high i) (h₂.high j)

end ComposeTensor

open ComposeTensor in
public theorem Pair.Ready.tens (h₁ : X₁.Ready ρ) (h₂ : X₂.Ready ρ) :
    (X₁.tens X₂).Ready ρ := by
  filter_upwards [h₁, h₂] with ℓ h₁ h₂
  obtain ⟨J₁, _, _, R₁, π₁, wt₁, d₁, hp₁, hw₁, h₁⟩ := h₁
  obtain ⟨J₂, _, _, R₂, π₂, wt₂, d₂, hp₂, hw₂, h₂⟩ := h₂
  exact ⟨J₁ × J₂, inferInstance, inferInstance, R₁.tens R₂, π₁ ⊗ₖ π₂,
    weight wt₁ wt₂, d₁ + d₂, projects hp₁ hp₂, fun _ => Nat.add_le_add (hw₁ _) (hw₂ _),
    (fusion R₁ R₂).drive boxOp (fun a b => excites a b) h₁ h₂⟩

namespace ComposeSum

variable (R₁ R₂) in
def fusion : Fusion R₁ R₂ (R₁.sum R₂) where
  op m n := fromBlocks m 0 0 n
  op_one _ := fromBlocks_one
  op_mul _ _ _ _ := by simp [fromBlocks_multiply]
  natural f m n := by simp [fromBlocks_map]
  entries₁ m := by
    rintro (i|i) (j|j)
    · exact .inr (.inr ⟨i, j, rfl⟩)
    · exact .inl rfl
    · exact .inl rfl
    · rw [fromBlocks_apply₂₂, Matrix.one_apply]
      split <;> simp
  entries₂ m := by
    rintro (i|i) (j|j)
    · rw [fromBlocks_apply₁₁, Matrix.one_apply]
      split <;> simp
    · exact .inl rfl
    · exact .inl rfl
    · exact .inr (.inr ⟨i, j, rfl⟩)
  op_left := rfl
  op_right := rfl
  op_tr := rfl
  op_pass ℓ δ σ := by rw [Pair.sum_pass]; rfl

omit [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂]
  [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂] in
lemma cast_mat (A : Type) [CommRing A] :
    imat A (fromBlocks π₁ 0 0 π₂) = fromBlocks (imat A π₁) 0 0 (imat A π₂) := by
  simp [imat, fromBlocks_map]

lemma projects (h₁ : Projects R₁ X₁ π₁ ℓ) (h₂ : Projects R₂ X₂ π₂ ℓ) :
    Projects (R₁.sum R₂) (X₁.sum X₂) (fromBlocks π₁ 0 0 π₂) ℓ where
  left := by simp [cast_mat, glSum_val, fromBlocks_multiply, h₁.left, h₂.left]
  right := by simp [cast_mat, glSum_val, fromBlocks_multiply, h₁.right, h₂.right]
  tr := by simp [cast_mat, glSum_val, fromBlocks_multiply, h₁.tr, h₂.tr]
  pass δ σ := by simp [cast_mat, glSum_val, fromBlocks_multiply, h₁.pass, h₂.pass]

omit [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂] in
lemma cast_vec (A : Type) [CommRing A] (x : J₁ → ℤ) (y : J₂ → ℤ) (a b : ℤ) :
    ivec A (Sum.elim (a • x) (b • y)) =
      Sum.elim ((a : A) • ivec A x) ((b : A) • ivec A y) := by
  ext (i|i) <;> simp [ivec]

lemma fixed {x : J₁ → ℤ} {y : J₂ → ℤ} (hx : Fixed R₁ ℓ x) (hy : Fixed R₂ ℓ y)
    (a b : ℤ) :
    Fixed (R₁.sum R₂) ℓ (Sum.elim (a • x) (b • y)) where
  left := by
    rw [cast_vec]
    simp [glSum_val, fromBlocks_mulVec_sumElim_diag, mulVec_smul, hx.left, hy.left]
  right := by
    rw [cast_vec]
    simp [glSum_val, fromBlocks_mulVec_sumElim_diag, mulVec_smul, hx.right, hy.right]
  tr := by
    rw [cast_vec]
    simp [glSum_val, fromBlocks_mulVec_sumElim_diag, mulVec_smul, hx.tr, hy.tr]
  pass δ σ := by
    rw [cast_vec]
    simp [glSum_val, fromBlocks_mulVec_sumElim_diag, mulVec_smul, hx.pass, hy.pass]

def weight (wt₁ : J₁ → ℕ) (wt₂ : J₂ → ℕ) (d₁ d₂ : ℕ) : J₁ ⊕ J₂ → ℕ :=
  Sum.elim (fun j => wt₁ j + d₂) (fun j => wt₂ j + d₁)

open Fusion (cost)

omit [DecidableEq J₁] [Fintype J₁] [DecidableEq J₂] [Fintype J₂] in
lemma boxMat {m n} (hm : S.MatInBox wt₁ c₁ m) (hn : S.MatInBox wt₂ c₂ n) :
    S.MatInBox (weight wt₁ wt₂ d₁ d₂) (cost c₁ c₂) (fromBlocks m 0 0 n) := by
  have h {a i j c : ℕ} (hc : c ≤ cost c₁ c₂) (ha : a * S.M^j ≤ S.s^c * S.M^i) (d : ℕ) :
      a * S.M^(j+d) ≤ S.s^cost c₁ c₂ * S.M^(i+d) := by
    rw [pow_add, pow_add, ← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (ha.trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right S.s_pos hc)))
  rintro (i|i) (j|j)
  · exact h (by unfold cost; omega) (hm i j) d₂
  · simp
  · simp
  · exact h (by unfold cost; omega) (hn i j) d₁

lemma boxOp : (fusion R₁ R₂).BoxOp wt₁ wt₂ (weight wt₁ wt₂ d₁ d₂) := by
  intro ℓ S c₁ c₂ g₁ g₂ h₁ h₂
  exact ⟨boxMat h₁.1 h₂.1, boxMat h₁.2 h₂.2⟩

-- Synchronized witnesses; we will use zero witnesses on the inactive side.
def witness {ι cmd : Type} (t : Type) [Fintype t]
    (R : Pair K p J) (S : Scale ℓ) (π : Matrix ι J ℤ) (wt : J → ℕ)
    (c : ℕ) (g : cmd → GL J ℤ) (x : ι → ℤ) : Prop :=
  ∃ (e : t → J → ℤ) (_ : ∀ i, Fixed R ℓ (e i)) (_ : ∀ i, S.InBox wt c (e i))
    (w : t → List cmd) (_ : ∀ i, (w i).length ≤ c),
    ∑ i, π *ᵥ ((((w i).map g).prod).val *ᵥ e i) = x

lemma witness_zero {ι cmd : Type} {t : Type} [Fintype t]
    {π : Matrix ι J ℤ} {c : ℕ} {g : cmd → GL J ℤ} :
    witness t R S π wt c g 0 := by
  have h (A : Type) [CommRing A] : ivec A (0 : J → ℤ) = 0 := by ext; simp [ivec]
  exact ⟨fun _ => 0, fun _ => by constructor <;> simp [h], by intro _ _; simp,
    fun _ => [], by simp, by simp⟩

omit [DecidableEq J] [Fintype J] in
lemma scale {c C : ℕ} {a : ℤ} {x : J → ℤ}
    (hx : S.InBox wt c x) (ha : a.natAbs ≤ S.M ^ d) (hc : c ≤ C) (j : J) :
    ((a • x) j).natAbs ≤ S.s ^ C * S.M ^ (wt j + d) := by
  rw [Pi.smul_apply, smul_eq_mul, mul_comm, Int.natAbs_mul, pow_add, ← mul_assoc]
  exact Nat.mul_le_mul ((hx j).trans
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right S.s_pos hc))) ha

omit [DecidableEq ι₁] [DecidableEq ι₂] [Fintype ι₁] [Fintype ι₂] in
lemma can {t : Type} [Fintype t] (ht : Fintype.card t ≤ cost c₁ c₂)
    {x y} (hx : witness t R₁ S π₁ wt₁ c₁ g₁ x) (hy : witness t R₂ S π₂ wt₂ c₂ g₂ y)
    (a b : ℤ) (ha : a.natAbs ≤ S.M ^ d₂) (hb : b.natAbs ≤ S.M ^ d₁) :
    CanExcite (R₁.sum R₂) S (fromBlocks π₁ 0 0 π₂) (weight wt₁ wt₂ d₁ d₂) (cost c₁ c₂)
      ((fusion R₁ R₂).join g₁ g₂) (Sum.elim (a • x) (b • y)) := by
  obtain ⟨e, he, he', w, hw, hx⟩ := hx
  obtain ⟨f, hf, hf', v, hv, hy⟩ := hy
  refine ⟨t, inferInstance, ht, fun i => Sum.elim (a • e i) (b • f i),
    fun i => fixed (he _) (hf _) a b, ?_,
    fun i => (w i).map Sum.inl ++ (v i).map Sum.inr, ?_, ?_⟩
  · rintro i (j|j)
    · exact scale (he' _) ha (show c₁ ≤ cost c₁ c₂ by unfold cost; omega) j
    · exact scale (hf' _) hb (show c₂ ≤ cost c₁ c₂ by unfold cost; omega) j
  · intro i
    rw [List.length_append, List.length_map, List.length_map]
    exact (Nat.add_le_add (hw _) (hv _)).trans (Nat.le_add_right ..)
  · have hm (m : GL J₁ ℤ) (n : GL J₂ ℤ) :
        ((fusion R₁ R₂).gl m n).val = fromBlocks m.val 0 0 n.val := rfl
    rw [← hx, ← hy, Finset.smul_sum, Finset.smul_sum]
    simp only [Fusion.word_join, hm, fromBlocks_mulVec_sumElim_diag, mulVec_smul]
    ext (i|i) <;> simp

omit [Fintype ι₁] [Fintype ι₂] in
lemma single {l₁ l₂ : ℤ}
    (h₁ : ∀ i, CanExcite R₁ S π₁ wt₁ c₁ g₁ (Pi.single i l₁))
    (h₂ : ∀ i, CanExcite R₂ S π₂ wt₂ c₂ g₂ (Pi.single i l₂))
    (hl₁ : l₁.natAbs ≤ S.M ^ d₁) (hl₂ : l₂.natAbs ≤ S.M ^ d₂) (i) :
    CanExcite (R₁.sum R₂) S (fromBlocks π₁ 0 0 π₂) (weight wt₁ wt₂ d₁ d₂) (cost c₁ c₂)
      ((fusion R₁ R₂).join g₁ g₂) (Pi.single i (l₁ * l₂)) := by
  cases i with
  | inl i =>
    obtain ⟨t, _, ht, hw⟩ := h₁ i
    have : Pi.single (Sum.inl i) (l₁ * l₂) =
        Sum.elim (l₂ • (Pi.single i l₁ : ι₁ → ℤ)) (l₁ • (0 : ι₂ → ℤ)) := by
      ext (j|j) <;> simp [Pi.single_apply, mul_comm]
    rw [this]
    exact can (ht.trans (by unfold cost; omega)) hw witness_zero _ _ hl₂ hl₁
  | inr i =>
    obtain ⟨t, _, ht, hw⟩ := h₂ i
    have : Pi.single (Sum.inr i) (l₁ * l₂) =
        Sum.elim (l₂ • (0 : ι₁ → ℤ)) (l₁ • (Pi.single i l₂ : ι₂ → ℤ)) := by
      ext (j|j) <;> simp [Pi.single_apply]
    rw [this]
    exact can (ht.trans (by unfold cost; omega)) witness_zero hw _ _ hl₂ hl₁

omit [Fintype ι₁] [Fintype ι₂] in
lemma excites
    (h₁ : Excites R₁ S π₁ wt₁ d₁ c₁ g₁)
    (h₂ : Excites R₂ S π₂ wt₂ d₂ c₂ g₂) :
    Excites (R₁.sum R₂) S (fromBlocks π₁ 0 0 π₂) (weight wt₁ wt₂ d₁ d₂) (d₁ + d₂) (cost c₁ c₂)
      ((fusion R₁ R₂).join g₁ g₂) where
  low i := single h₁.low h₂.low (pow_pos S.M_pos _) (pow_pos S.M_pos _) i
  high i := by
    rw [pow_add]
    exact single h₁.high h₂.high (by simp) (by simp) i

end ComposeSum

open ComposeSum in
public theorem Pair.Ready.sum (h₁ : X₁.Ready ρ) (h₂ : X₂.Ready ρ) :
    (X₁.sum X₂).Ready ρ := by
  filter_upwards [h₁, h₂] with ℓ h₁ h₂
  obtain ⟨J₁, _, _, R₁, π₁, wt₁, d₁, hp₁, hw₁, h₁⟩ := h₁
  obtain ⟨J₂, _, _, R₂, π₂, wt₂, d₂, hp₂, hw₂, h₂⟩ := h₂
  refine ⟨_, _, _, R₁.sum R₂, _, weight wt₁ wt₂ d₁ d₂, d₁ + d₂, projects hp₁ hp₂, ?_,
    (fusion R₁ R₂).drive boxOp (fun a b => excites a b) h₁ h₂⟩
  rintro (i|i)
  · exact Nat.add_le_add_right (hw₁ i) _
  · rw [Nat.add_comm]
    exact Nat.add_le_add_right (hw₂ i) _

/-- Trivial drive. No commands. -/
public theorem Pair.ready_trivial : (trivial K p J).Ready ρ := by
  filter_upwards with ℓ
  refine ⟨J, inferInstance, inferInstance, trivial K p J, 1, 0, 0, ?_, by simp, ?_⟩
  · constructor <;> simp [imat]
  refine ⟨1, .of_forall fun a => .of_forall fun B => .of_forall fun L =>
    ⟨0, fun Y _ _ v ε _ => ⟨⊥, inferInstance, .of_forall fun k => ?_⟩⟩⟩
  let S : Scale ℓ := ⟨a, B, L, k⟩
  let D : Panel J S Unit Empty := ⟨fun _ => 1, Empty.elim, Empty.elim⟩
  refine ⟨Unit, Empty, inferInstance, inferInstance, inferInstance, inferInstance, D,
    ?_, ?_, Empty.elim, ?_, ?_⟩
  · constructor <;> simp
  · have h (i : J) : CanExcite (trivial K p J) S 1 0 1 D.g (Pi.single i 1) := by
      have columnOne : (1 : Matrix J J ℤ).col i = Pi.single i 1 := by
        ext; simp [Matrix.one_apply, Pi.single_apply]
      refine ⟨Unit, inferInstance, by simp, fun _ => Pi.single i 1,
        ?_, ?_, fun _ => [], by simp, by simp [columnOne]⟩
      · intro _
        constructor <;> simp
      · intro _ j
        by_cases he : j = i
        · simpa [he] using! S.s_pos
        · simp [he]
    exact ⟨h, by simpa using h⟩
  · constructor <;> simp
  · intro _ _
    refine ⟨Empty.elim, ?_, fun _ _ => ⟨fun _ => 1, fun _ => Fusion.one_mem_box, by simp⟩⟩
    constructor <;> simp

end OAI.NumberTheory.Transcendence.Exponential.Transport
