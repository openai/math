module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-!
# Replication with padding

Embed several copies of one index type into another. Place identical
matrix blocks on those copies, with diagonal entries on remaining indices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Raw

open Matrix Classical

structure Tile (I J : Type) where
  n : ℕ
  f : I × Fin n ↪ J

namespace Tile

variable {I J R : Type} (t : Tile I J)

def put (s : Fin t.n) (i : I) : J := t.f (i,s)

/-- Leftover indices. -/
abbrev Spare := {j // j ∉ Set.range t.f}

def split : (I × Fin t.n) ⊕ t.Spare ≃ J :=
  ((Equiv.ofInjective _ t.f.injective).sumCongr (Equiv.refl _)).trans
    (Equiv.sumCompl (· ∈ Set.range t.f))

@[simp] lemma split_left (i s) : t.split (.inl (i,s)) = t.put s i := rfl

@[simp] lemma split_right (r) : t.split (.inr r) = r.val := rfl

lemma split_put (s i) : t.split.symm (t.put s i) = .inl (i,s) :=
  t.split.symm_apply_apply (.inl (i,s))

lemma split_spare (r : t.Spare) : t.split.symm r.val = .inr r :=
  t.split.symm_apply_apply (.inr r)

lemma put_inj (s) : Function.Injective (t.put s) :=
  fun _ _ he => congrArg Prod.fst (t.f.injective he)

/-- Entry not in a replicated block or on the diagonal. -/
def Far (x y : J) : Prop := x ≠ y ∧ ¬ ∃ s i j, x = t.put s i ∧ y = t.put s j

lemma entry (x y : J) :
    (∃ s i j, x = t.put s i ∧ y = t.put s j) ∨ (∃ r : t.Spare, x = r ∧ y = r) ∨ t.Far x y := by
  refine or_iff_not_imp_left.mpr fun h => ?_
  rcases eq_or_ne x y with rfl|hne
  · obtain ⟨(⟨i,s⟩|r),rfl⟩ := t.split.surjective x
    · exact (h ⟨s,i,i,rfl,rfl⟩).elim
    · exact .inl ⟨r,rfl,rfl⟩
  · exact .inr ⟨hne,h⟩

section
variable [DecidableEq J]

def pad [Zero R] (M : Matrix I I R) (d : t.Spare → R) : Matrix J J R :=
  reindex t.split t.split (fromBlocks (blockDiagonal (fun _ => M)) 0 0 (diagonal d))

section
variable [Zero R] (M : Matrix I I R) (d : t.Spare → R)

@[simp] lemma pad_put (s i j) : t.pad M d (t.put s i) (t.put s j) = M i j := by
  simp [pad,split_put]

@[simp] lemma pad_spare (r : t.Spare) : t.pad M d r r = d r := by
  simp [pad,split_spare]

lemma Far.pad {t : Tile I J} {x y} (h : t.Far x y)
    (M : Matrix I I R) (d : t.Spare → R) : t.pad M d x y = 0 := by
  obtain ⟨x,rfl⟩ := t.split.surjective x
  obtain ⟨y,rfl⟩ := t.split.surjective y
  rw [Tile.pad,reindex_apply,submatrix_apply,Equiv.symm_apply_apply,Equiv.symm_apply_apply]
  rcases x with ⟨i,s⟩|r <;> rcases y with ⟨j,l⟩|r' <;> try rfl
  · rw [fromBlocks_apply₁₁,blockDiagonal_apply, if_neg]
    rintro (rfl : s = l); exact h.2 ⟨s,i,j,rfl,rfl⟩
  · exact diagonal_apply_ne _ (fun he => h.1 (by rw [he]))

end

lemma pad_sub [AddGroup R] (M N : Matrix I I R) (d e : t.Spare → R) :
    t.pad (M - N) (d - e) = t.pad M d - t.pad N e := by
  ext x y
  rcases t.entry x y with ⟨s,i,j,rfl,rfl⟩ | ⟨r,rfl,rfl⟩ | h
  · simp
  · simp
  · simp [h.pad]

lemma pad_one [DecidableEq I] [Zero R] [One R] : t.pad (1 : Matrix I I R) 1 = 1 := by
  ext x y
  rcases t.entry x y with ⟨s,i,j,rfl,rfl⟩ | ⟨r,rfl,rfl⟩ | h
  · simp [one_apply,(t.put_inj s).eq_iff]
  · simp
  · simp [h.pad,one_apply,h.1]

variable [Fintype I] [Fintype J]

lemma pad_mul [CommRing R] (M N : Matrix I I R) (d e : t.Spare → R) :
    t.pad (M * N) (d * e) = t.pad M d * t.pad N e := by
  unfold pad
  rw [reindex_apply,reindex_apply,reindex_apply,submatrix_mul_equiv, fromBlocks_multiply]
  simp [diagonal_mul_diagonal,← blockDiagonal_mul]
  rfl

lemma det_pad [CommRing R] [DecidableEq I] (M : Matrix I I R) :
    (t.pad M 1).det = M.det ^ t.n := by
  rw [pad,det_reindex_self,det_fromBlocks_zero₁₂,det_blockDiagonal]
  simp

lemma unit_pad [CommRing R] [DecidableEq I] {M : Matrix I I R} (h : IsUnit M) :
    IsUnit (t.pad M 1) := by
  rw [isUnit_iff_isUnit_det,det_pad]
  exact ((isUnit_iff_isUnit_det _).mp h).pow _

variable [Field R]

private lemma rank_count {A : Type} [Fintype A] [DecidableEq A]
    (M : Matrix A A R) (h : M.IsDiag) :
    M.rank = ∑ x, if M x x ≠ 0 then 1 else 0 := by
  conv_lhs => rw [← h.diagonal_diag]
  rw [rank_diagonal,Fintype.card_subtype,Finset.sum_boole,Nat.cast_id]
  rfl

private lemma rank_pad_diag [DecidableEq I] (M : Matrix I I R) (h : M.IsDiag)
    (d : t.Spare → R) :
    (t.pad M d).rank = t.n * M.rank + ∑ x, if d x ≠ 0 then 1 else 0 := by
  have h' : (t.pad M d).IsDiag := by
    intro x y hne
    rcases t.entry x y with ⟨s,i,j,rfl,rfl⟩ | ⟨r,rfl,rfl⟩ | hf
    · rw [pad_put]
      exact h (by rintro rfl; exact hne rfl)
    · simp at hne
    · exact hf.pad ..
  rw [rank_count _ h',rank_count _ h,← t.split.sum_comp,
    Fintype.sum_sum_type,Fintype.sum_prod_type_right]
  simp only [split_left,split_right,pad_put,pad_spare]
  simp

-- Same pivot argument as `rank_infM` in ShaFiniteness.Op.Port.
open Matrix.TransvectionStruct in
private lemma rank_pad (M : Matrix I I R) (d : t.Spare → R) :
    (t.pad M d).rank = t.n * M.rank + ∑ x, if d x ≠ 0 then 1 else 0 := by
  obtain ⟨l,r,a,e⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hd (l : List (TransvectionStruct I R)) : IsUnit (l.map toMatrix).prod.det := by simp
  have hd' (l : List (TransvectionStruct I R)) :
      IsUnit (t.pad (l.map toMatrix).prod 1).det := by
    rw [det_pad]
    exact (hd l).pow _
  rw [e]
  conv_lhs => rw [show d = 1*d*1 by simp,pad_mul,pad_mul]
  rw [rank_mul_eq_left_of_isUnit_det _ _ (hd r),
    rank_mul_eq_left_of_isUnit_det _ _ (hd' r),
    rank_mul_eq_right_of_isUnit_det _ _ (hd l),
    rank_mul_eq_right_of_isUnit_det _ _ (hd' l)]
  exact t.rank_pad_diag _ (isDiag_diagonal _) _

lemma rank_pad_zero (M : Matrix I I R) : (t.pad M 0).rank = t.n * M.rank := by
  rw [rank_pad]; simp

lemma rank_pad_le (M : Matrix I I R) (d : t.Spare → R) :
    (t.pad M d).rank ≤ t.n * M.rank + Nat.card t.Spare := by
  rw [rank_pad,Nat.card_eq_fintype_card,Finset.sum_boole,Nat.cast_id]
  exact Nat.add_le_add_left (Finset.card_le_univ _) _

end

section

variable [Fintype I] [Fintype J]

lemma card :
    t.n * Fintype.card I + Nat.card t.Spare = Fintype.card J := by
  simpa [Nat.card_eq_fintype_card,mul_comm] using Nat.card_congr t.split

lemma card_le : t.n * Fintype.card I ≤ Fintype.card J :=
  (Nat.le_add_right ..).trans_eq t.card

def Dense (ε : ℝ) : Prop :=
  (1 - ε) * Fintype.card J ≤ t.n * (Fintype.card I : ℝ)

lemma spare_le {ε} (h : t.Dense ε) :
    (Nat.card t.Spare : ℝ) ≤ ε * Fintype.card J := by
  unfold Dense at h
  have hc := congrArg (Nat.cast (R := ℝ)) t.card
  push_cast at hc
  linarith

variable [Field R] {M : Matrix I I R} {ε : ℝ}

private lemma rank_calc (h : (M.rank : ℝ) ≤ ε * Fintype.card I) (hε : 0 ≤ ε) :
    ((t.n * M.rank : ℕ) : ℝ) ≤ ε * Fintype.card J := by
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg t.n)).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast t.card_le) hε

variable [DecidableEq J]

lemma rank_ratio_zero (h : (M.rank : ℝ) ≤ ε * Fintype.card I) (hε : 0 ≤ ε) :
    ((t.pad M 0).rank : ℝ) ≤ ε * Fintype.card J := by
  rw [rank_pad_zero]; exact t.rank_calc h hε

lemma rank_ratio {δ} (h : (M.rank : ℝ) ≤ ε * Fintype.card I)
    (hε : 0 ≤ ε) (hd : t.Dense δ) (d : t.Spare → R) :
    ((t.pad M d).rank : ℝ) ≤ (ε + δ) * Fintype.card J := by
  rw [add_mul]
  apply le_trans _ (add_le_add (t.rank_calc h hε) (t.spare_le hd))
  exact_mod_cast t.rank_pad_le M d

end

/-! ## Product indices -/

/-- Prefix indices. -/
def pre (X : Type) : Tile (X × I) (X × J) where
  n := t.n
  f := (Equiv.prodAssoc _ _ _).toEmbedding.trans ((Function.Embedding.refl X).prodMap t.f)

/-- Suffix indices. -/
def post (X : Type) : Tile (I × X) (J × X) where
  n := t.n
  f := ((Equiv.prodComm I X).toEmbedding.prodMap (Function.Embedding.refl _)).trans
    ((t.pre X).f.trans (Equiv.prodComm X J).toEmbedding)

variable {X : Type}

lemma put_pre (s) (x : X × I) : (t.pre X).put s x = (x.1,t.put s x.2) := rfl

lemma put_post (s) (x : I × X) : (t.post X).put s x = (t.put s x.1,x.2) := rfl

lemma Far.post {t : Tile I J} {u v} (h : t.Far u v) (x y : X) :
    (t.post X).Far (u,x) (v,y) := by
  refine ⟨fun e => h.1 (congrArg Prod.fst e),?_⟩
  rintro ⟨s,i,j,he,hf⟩
  exact h.2 ⟨s,i.1,j.1,congrArg Prod.fst he,congrArg Prod.fst hf⟩

lemma pad_post_spare [DecidableEq J] [DecidableEq X] [Zero R] [One R]
    (M : Matrix (I × X) (I × X) R) (r : t.Spare) (x y : X) :
    (t.post X).pad M 1 (r,x) (r,y) = if x = y then 1 else 0 := by
  have hn : (r.val,x) ∉ Set.range (t.post X).f := by
    rintro ⟨⟨⟨i,z⟩,s⟩,he⟩
    exact r.property ⟨(i,s),congrArg Prod.fst he⟩
  split
  · subst y; exact (t.post X).pad_spare M 1 ⟨_,hn⟩
  · refine Far.pad ⟨by simp [*],?_⟩ M 1
    rintro ⟨s,i,_,he,-⟩
    exact hn ⟨(i,s),he.symm⟩

variable {t} [Fintype I] [Fintype J] {ε : ℝ}

lemma Dense.pre (h : t.Dense ε) (X : Type) [Fintype X] : (t.pre X).Dense ε := by
  rw [Dense,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,
    mul_left_comm (1 - ε),mul_left_comm (↑(t.pre X).n : ℝ)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

lemma Dense.post (h : t.Dense ε) (X : Type) [Fintype X] : (t.post X).Dense ε := by
  rw [Dense,Fintype.card_prod,Fintype.card_prod,Nat.cast_mul,Nat.cast_mul,← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)

end Tile
end OAI.NumberTheory.ShaFiniteness.Jets.Raw
