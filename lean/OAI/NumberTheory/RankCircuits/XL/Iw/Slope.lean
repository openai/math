module

public import OAI.NumberTheory.RankCircuits.XL.Iw.Drum

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Iw

open Nat (Primes)
open Module (End)

variable {p : Primes} {H : Type} [AddCommGroup H] [Module ℤ_[p] H]
  {ι κ : Type} {D : Fin 3 → End ℤ_[p] H} {l l' : List (Option ι)} {f g : End ℤ_[p] H}
  {M N E : Submodule ℤ_[p] H} {x y : H} {m n d : ℕ}

def cylinder (D : Fin 3 → End ℤ_[p] H) (k : ℕ) : End ℤ_[p] H :=
  drum (ink D) (stud 0 k) (stud 1 k) (stud 2 k)

lemma cylinder_from (D : Fin 3 → End ℤ_[p] H) (k : ℕ) (i : Fin 3) :
    ∃ j l, cylinder D k = drum (ink D) (stud i k) (stud j k) (stud l k) := by
  unfold cylinder
  fin_cases i
  · exact ⟨1,2,rfl⟩
  · exact ⟨2,0,drum_cycle ..⟩
  · exact ⟨0,1,(drum_cycle ..).symm⟩

lemma long_block (a : Multiset (Option (Fin 3))) (k : ℕ) (ha : 16*k ≤ a.card) :
    ∃ i, Multiset.replicate (4*k) i ≤ a := by
  by_contra! h
  have lt (i) : a.count i < 4*k := by
    by_contra! ge
    exact h i (Multiset.le_count_iff_replicate_le.mp ge)
  exact lt_irrefl _ (calc
    16*k ≤ a.card := ha
    _ = ∑ i, a.count i := (Multiset.sum_count_eq_card (fun _ _ => Finset.mem_univ _)).symm
    _ < ∑ _i : Option (Fin 3), 4*k :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => lt i)
    _ = 16*k := by simp; omega)

variable {k t : ℕ}

lemma Thin.lift (h : Thin D E t) (hk : 0 < k) (lock : Locked D E k)
    (holds : Holds D M) (sub : ∀ x ∈ M, p.val • x = 0 → x ∈ E)
    (xm : x ∈ M) (cx : Cool D d (p.val • x)) (z : cylinder D k x = 0) :
    Cool D (d + 16*k) x := by
  apply h.grade.descend (h.depth x)
  intro a ha hx
  by_cases hn : none ∈ a
  · obtain ⟨b, rfl⟩ := peel_mem hn
    rw [Multiset.card_add, Multiset.card_singleton] at ha hx
    rw [h.grade.peel_p hx b le_rfl]
    exact cx.blank b (by omega)
  obtain ⟨i, hi⟩ := long_block a k (by omega)
  cases i with
  | none =>
    exact (hn (Multiset.count_pos.mp (lt_of_lt_of_le (by omega)
      (Multiset.le_count_iff_replicate_le.mpr hi)))).elim
  | some i =>
    obtain ⟨r, rfl⟩ := exists_add_of_le (show stud i (4*k) ≤ a from hi)
    rw [Multiset.card_add, stud_card] at ha hx
    obtain ⟨j, l, e⟩ := cylinder_from D k i
    rw [e] at z
    refine drum_vanish i j l h.grade lock hx (fun u => sub _ (holds.tint xm _) ?_) z
    rw [← map_nsmul]
    exact cx.blank _ (by rw [Multiset.card_add, stud_card]; omega)

lemma Thin.roll (h : Thin D E t) : ∃ b C, Roller D E b C := by
  obtain ⟨k, hk, lock⟩ := h.lock
  refine ⟨cylinder D k, 16*k, rolls_drum D hk 0 1 2, ?_, ?_⟩
  · apply (h.finite (0 + 16*k)).subset
    rintro x ⟨xe, z⟩
    exact ⟨xe, h.lift hk lock h.holds (fun _ h _ => h) xe (cool_zero_iff.mpr (h.tor x xe)) z⟩
  · intro F holds sub m
    induction m with
    | zero =>
      intro x _ hx _
      rw [pow_zero, one_smul] at hx
      rw [hx]
      exact cool_zero _ _
    | succ m ih =>
      intro x xm hx z
      rw [Nat.mul_succ]
      refine h.lift hk lock holds sub xm (ih _ (F.nsmul_mem xm _) ?_ ?_) z
      · rwa [← mul_smul, ← pow_succ]
      · rw [map_nsmul, z, smul_zero]

end OAI.NumberTheory.RankCircuits.XL.Iw
