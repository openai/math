module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Depth
public import OAI.NumberTheory.RankCircuits.XL.Auto.Residue

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : ι → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

lemma digit_inj (hx : x ≠ 0) : Function.Injective (fun i : Fin p.val => i.val • x) := by
  have h (i j : Fin p.val) (hlt : i < j) (e : i.val • x = j.val • x) : False := by
    have u := (Auto.padic_isUnit_natCast p (j.val - i.val)).mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    apply hx
    apply u.smul_eq_zero.mp
    rw [Nat.cast_sub hlt.le, sub_smul, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, e,
      sub_self]
  intro i j e
  rcases lt_trichotomy i j with hlt|he|hgt
  · exact (h i j hlt e).elim
  · exact he
  · exact (h j i hgt e.symm).elim

lemma dice [Fintype ι] [LinearOrder κ] (w : ι → κ) (t : ι → End ℤ_[p] H)
    (hyp : ∀ i, ∃ x ∈ M, t i x ≠ 0 ∧ (∀ j, w i ≤ w j → i ≠ j → t j x = 0)) :
    ∃ s : Finset H, s.card = p.val ^ Fintype.card ι ∧ (∀ x ∈ s, x ∈ M) := by
  classical
  choose x xm hx vanish using hyp
  let f (a : ι → Fin p.val) := ∑ i, (a i).val • x i
  have inject : Function.Injective f := by
    intro a b e
    by_contra ne
    obtain ⟨k, hk⟩ := Function.ne_iff.mp ne
    obtain ⟨j, hj, max⟩ := (Finset.univ.filter (fun i => a i ≠ b i)).exists_max_image w
      ⟨k, by simpa using hk⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj max
    have he := congrArg (t j) e
    simp only [f, map_sum, map_nsmul] at he
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j
      (Finset.mem_univ _), sub_eq_zero] at he
    · exact hj (digit_inj (p := p) (hx j) he)
    · intro i _ hij
      by_cases hi : a i = b i
      · rw [hi, sub_self]
      · rw [vanish i j (max i hi) hij, smul_zero, smul_zero, sub_self]
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ inject, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  · intro y hy
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hy
    exact M.sum_mem fun i _ => M.nsmul_mem (xm i) _

end OAI.NumberTheory.RankCircuits.XL.Iw
