module
public import OAI.NumberTheory.RankCircuits.XL.Patch.Wash

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open Function

variable {p : Nat.Primes}

open Wash

variable {α ρ : Type}

abbrev Word (α : Type) := Wash.Line α

structure Tile (α : Type) where
  mark : α
  body : Word α
  right : Word α

def Tile.left (T : Tile α) : Word α := some T.mark :: T.body

structure Floor (α ρ : Type) where
  tile : ρ → Tile α
  once (i) : some (tile i).mark ∉ (tile i).body
  unique {i j a} : a ∈ (tile i).left → a ∈ (tile j).left → i = j
  apart {i j a} : a ∈ (tile i).left → a ∉ (tile j).right

namespace Floor
open Classical

def cnt (l : Word α) : Option α → ℤ := fun a => l.count a

lemma cnt_ge (l : Word α) (a) : 0 ≤ cnt l a := Int.natCast_nonneg _

lemma cnt_zero {l : Word α} {a} (h : a ∉ l) : cnt l a = 0 := by
  simp [cnt,List.count_eq_zero_of_not_mem h]

lemma cnt_nil : cnt ([] : Word α) = 0 := funext fun _ => by simp [cnt]

lemma cnt_append (l m : Word α) : cnt (l++m) = cnt l + cnt m := by
  funext a
  simp [cnt]

lemma cnt_cons (a : Option α) (l : Word α) (b) :
    cnt (a :: l) b = cnt l b + (if a = b then 1 else 0) := by
  by_cases e : a = b <;> simp [cnt,e]

lemma cnt_perm {l m : Word α} : cnt l = cnt m ↔ l.Perm m := by
  simp [List.perm_iff_count,funext_iff,cnt]

lemma cnt_div {l m : Word α} (h : ∀ a ∈ l, cnt l a ≤ cnt m a) :
    ∃ k, m.Perm (l++k) := by
  have s := List.subperm_ext_iff.mpr (show ∀ a ∈ l, l.count a ≤ m.count a from
    fun a ha => Int.ofNat_le.mp (h _ ha))
  exact ⟨m.diff l,List.perm_iff_count.mpr fun a => by
    rw [List.count_append,List.count_diff,Nat.add_sub_of_le (s.count_le a)]⟩

variable (F : Floor α ρ)

def key (i : ρ) := some (F.tile i).mark

lemma belongs (i) : F.key i ∈ (F.tile i).left := List.mem_cons_self

lemma left_key (i j) : cnt (F.tile i).left (F.key j) = if j = i then 1 else 0 := by
  split
  · subst j
    rw [Tile.left,key,cnt_cons,cnt_zero (F.once i),ite_eq_left rfl,zero_add]
  · rename_i h
    exact cnt_zero (fun ha => h (F.unique (F.belongs j) ha))

lemma right_key (i j) : cnt (F.tile i).right (F.key j) = 0 :=
  cnt_zero (F.apart (F.belongs j))

def changeVec (i : ρ) := cnt (F.tile i).left - cnt (F.tile i).right

variable [Fintype ρ]

/-- Counts reduced modulo tile relations; zero at the marks. -/
def balance (l : Word α) :=
  cnt l - ∑ i, cnt l (F.key i) • F.changeVec i

lemma balance_append (l m : Word α) : F.balance (l++m) = F.balance l + F.balance m := by
  simp only [balance,cnt_append,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  abel

lemma balance_perm {l m : Word α} (h : l.Perm m) : F.balance l = F.balance m := by
  rw [balance,balance,cnt_perm.mpr h]

lemma balance_tile (i : ρ) : F.balance (F.tile i).left = F.balance (F.tile i).right := by
  simp [balance,left_key,right_key,ite_smul,changeVec]

lemma balance_left (l : Word α) {i : ρ} {a} (ha : a ∈ (F.tile i).left) :
    F.balance l a = cnt l a - cnt l (F.key i) * cnt (F.tile i).left a := by
  rw [balance,Pi.sub_apply,Finset.sum_apply,Fintype.sum_eq_single i]
  · rw [Pi.smul_apply,changeVec,Pi.sub_apply,cnt_zero (F.apart ha),sub_zero,smul_eq_mul]
  · intro j hj
    rw [Pi.smul_apply,changeVec,Pi.sub_apply,cnt_zero (F.apart ha),sub_zero,
      cnt_zero (fun h => hj (F.unique h ha)),smul_zero]

lemma balance_key (l : Word α) (i : ρ) : F.balance l (F.key i) = 0 := by
  rw [F.balance_left l (F.belongs i),left_key,ite_eq_left rfl,mul_one,sub_self]

lemma extra {l m : Word α} (h : F.balance l = F.balance m)
    {i} (hi : cnt m (F.key i) < cnt l (F.key i)) :
    ∃ k, l.Perm ((F.tile i).left ++ k) := by
  apply cnt_div
  intro a ha
  have e := congrFun h a
  rw [F.balance_left _ ha,F.balance_left _ ha] at e
  have le := mul_le_mul_of_nonneg_right (show cnt m (F.key i) + 1 ≤ cnt l (F.key i) by omega)
    (cnt_ge (F.tile i).left a)
  rw [add_mul,one_mul] at le
  have := cnt_ge m a
  omega

lemma same {l m : Word α} (h : F.balance l = F.balance m)
    (eq : ∀ i, cnt l (F.key i) = cnt m (F.key i)) : l.Perm m := by
  simpa only [balance,eq,sub_left_inj,cnt_perm] using h

end Floor
end OAI.NumberTheory.RankCircuits.XL.Pit
