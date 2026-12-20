module
public import OAI.NumberTheory.RankCircuits.XL.Pit.Tile

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Pit
open Function

variable {p : Nat.Primes}

open Wash Classical
namespace Floor

variable {α ρ : Type} [Fintype ρ]
variable (F : Floor α ρ) (w : Weight α)

section normalize

def marks (l : Word α) : ℤ := ∑ i, cnt l (F.key i)

def Normal (l : Word α) : Prop := ∀ i k, ¬ l.Perm ((F.tile i).left ++ k)

variable {w} {A : Type} [CommRing A] [Algebra ℤ_[p] A] {f : α → A}

def Stuck (p : Nat.Primes) (w : Weight α) {A : Type} [CommRing A] [Algebra ℤ_[p] A]
    (f : α → A) : Prop :=
  ∀ i, Dye p w f (F.tile i).left (F.tile i).right

lemma shorten (i : ρ) (l k) (e : l.Perm ((F.tile i).left ++ k)) :
    (F.marks ((F.tile i).right ++ k)).toNat < (F.marks l).toNat := by
  simp only [marks,cnt_perm.mpr e,cnt_append,Pi.add_apply,left_key,right_key,
    zero_add,Finset.sum_add_distrib]
  rw [Fintype.sum_ite_eq']
  have : 0 ≤ ∑ j, cnt k (F.key j) := Finset.sum_nonneg (fun _ _ => cnt_ge _ _)
  omega

lemma normal (h : F.Stuck p w f) (l : Word α) :
    ∃ s, F.balance l = F.balance s ∧ Dye p w f l s ∧ F.Normal s := by
  induction n : (F.marks l).toNat using Nat.strong_induction_on generalizing l with
  | h n ih =>
    by_cases ok : F.Normal l
    · exact ⟨l,rfl,Dye.refl _,ok⟩
    unfold Normal at ok
    push Not at ok
    obtain ⟨i,k,e⟩ := ok
    obtain ⟨s,bs,ds,ns⟩ := ih _ ((F.shorten _ _ _ e).trans_eq n) _ rfl
    refine ⟨s,?_,(Dye.perm e).trans (((h i).append_right k).trans ds),ns⟩
    rw [F.balance_perm e,balance_append,balance_tile, ← balance_append,bs]

lemma dye (h : F.Stuck p w f) {l m} (e : F.balance l = F.balance m) : Dye p w f l m := by
  obtain ⟨s,bs,ds,ns⟩ := F.normal h l
  obtain ⟨t,bt,dt,nt⟩ := F.normal h m
  rw [bs,bt] at e
  refine ds.trans ((Dye.perm (F.same e ?_)).trans dt.symm)
  intro i
  apply le_antisymm
  · by_contra! hi
    obtain ⟨k,hk⟩ := F.extra e hi
    exact ns i k hk
  · by_contra! hi
    obtain ⟨k,hk⟩ := F.extra e.symm hi
    exact nt i k hk

end normalize

section amount
variable [Fintype α]

def amount : (Option α → ℤ) →+ ℤ where
  toFun c := ∑ a, c a * w.weight a
  map_zero' := by simp
  map_add' := by simp [add_mul,Finset.sum_add_distrib]

lemma amount_cnt (l : Word α) : amount w (cnt l) = w.mass l := by
  change ∑ a, cnt l a * (w.weight a : ℤ) = _
  induction l with
  | nil => simp [cnt_nil]
  | cons a l ih =>
    simp [cnt_cons,add_mul,Finset.sum_add_distrib,ih,add_comm]

lemma amount_balance (h : ∀ i, w.mass (F.tile i).left = w.mass (F.tile i).right) (l) :
    amount w (F.balance l) = w.mass l := by
  simp only [balance,changeVec,map_sub,map_sum,map_zsmul,amount_cnt,h,sub_self,
    smul_zero,Finset.sum_const_zero,sub_zero]

lemma balance_eq (h : ∀ i, w.mass (F.tile i).left = w.mass (F.tile i).right)
    {l m} (hm : w.mass l = w.mass m)
    (e : ∀ a, F.balance l (some a) = F.balance m (some a)) :
    F.balance l = F.balance m := by
  funext x
  cases x with
  | some a => exact e _
  | none =>
    have eq := (F.amount_balance w h l).trans ((congrArg _ hm).trans (F.amount_balance w h m).symm)
    simpa [amount,Fintype.sum_option,e] using eq

end amount

lemma balance_single_none (a : α) : F.balance [none] (some a) = 0 := by
  simp [balance,cnt,key]

end Floor

theorem Floor.page {α ρ : Type} [Finite α] [Finite ρ]
    (F : Floor α ρ) (w : Weight α)
    (d : ℕ) (bound : Nat.card α ≤ d + Nat.card ρ) :
    ∃ color : α → Fin d → ℤ, ∀ {p : Nat.Primes} {A : Type}
      [CommRing A] [Algebra ℤ_[p] A] {f : α → A},
      F.Stuck p w f → Ties p ⟨w,color⟩ f := by
  cases nonempty_fintype α
  cases nonempty_fintype ρ
  let g (i : ρ) := (F.tile i).mark
  have inj : Injective g := by
    intro i j e
    have he : F.key i = F.key j := congrArg some e
    exact F.unique (F.belongs i) (he.symm ▸ F.belongs j)
  let U := {a // a ∉ Set.range g}
  obtain ⟨e⟩ : Nonempty (U ↪ Fin d) := Embedding.nonempty_of_card_le (by
    unfold U
    rw [Fintype.card_fin,Fintype.card_subtype_compl,
      ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      (show Nat.card {a // a ∈ Set.range g} = _ from Nat.card_range_of_injective inj)]
    omega)
  let c (a : α) := extend e (fun u => F.balance [some a] (some u.val)) 0
  let t : Tone α (Fin d) := ⟨w,c⟩
  have tail (u : U) (l) : t.tail l (e u) = F.balance l (some u.val) := by
    induction l with
    | nil => simp [balance,cnt_nil]
    | cons x l ih =>
      rw [Tone.tail_cons,Pi.add_apply,ih,show x::l = [x]++l from rfl,
        balance_append,Pi.add_apply,add_left_inj]
      cases x with
      | none => rw [balance_single_none]; rfl
      | some a => change c a _ = _; exact e.injective.extend_apply _ _ u
  refine ⟨c, ?_⟩
  intro p A _ _ f h l m hm ht
  apply F.dye h
  apply F.balance_eq w (fun i => (h i).1) hm
  intro a
  by_cases ha : a ∈ Set.range g
  · obtain ⟨i,rfl⟩ := ha
    exact (F.balance_key l i).trans (F.balance_key m i).symm
  · let u : U := ⟨a,ha⟩
    exact (tail u l).symm.trans ((congrFun ht (e u)).trans (tail u m))

end OAI.NumberTheory.RankCircuits.XL.Pit
