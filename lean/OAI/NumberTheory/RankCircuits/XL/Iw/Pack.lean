module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Grade

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

section

variable [Fintype ι]

def pack (f : ι → ℕ) : Multiset ι :=
  ∑ i, Multiset.replicate (f i) i

lemma count_pack [DecidableEq ι] (f : ι → ℕ) (i) : (pack f).count i = f i := by
  let h : Multiset ι →+ ℕ := ⟨⟨Multiset.count i, Multiset.count_zero i⟩, Multiset.count_add i⟩
  change h (pack f) = f i
  rw [pack, map_sum]
  change ∑ j, (Multiset.replicate (f j) j).count i = _
  simp [Multiset.count_replicate]

lemma pack_injective : Function.Injective (pack (ι := ι)) := by
  classical
  intro f g e; funext i; rw [← count_pack f, ← count_pack g, e]

lemma card_pack (f : ι → ℕ) : (pack f).card = ∑ i, f i := by
  classical
  rw [← Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)]
  simp [count_pack]

end

lemma peel_mem {a : Multiset ι} {i} (h : i ∈ a) : ∃ b, a = b + {i} := by
  obtain ⟨b, rfl⟩ := Multiset.exists_cons_of_mem h
  exact ⟨b, by rw [add_comm, Multiset.singleton_add]⟩

lemma p_large (p : Primes) (n : ℕ) : n < p.val ^ n :=
  (Nat.lt_two_pow_self).trans_le (Nat.pow_le_pow_left p.property.two_le _)

end OAI.NumberTheory.RankCircuits.XL.Iw
