module

public import OAI.NumberTheory.Langlands.Format
import OAI.CategoryTheory.Langlands.ExactChainBasic
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Propagation in laced tests

* On objects supported in degree zero, a lacing of the test implies
  exactness.
* A uniform lower phase bound (vanishing to the right in cohomological
  index) propagates to the last term.
* If the degree-zero test is exact, concentration at phase zero
  propagates to the last term too.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open CategoryTheory.Langlands

variable {E : Ac.{0}} [Abel E] {X : ℕ → ℤ → E}
  {d : ∀ k, Mor (X k 0) (X (k+1) 0)} {n : ℕ}

open scoped Ac

private lemma epi_zero {A B : E} {f : Mor A B} (e : f.Epic) (h : IsZeroA A) :
    IsZeroA B :=
  e.cancel.mp ((h.eq_from _).trans (h.eq_from _).symm)

namespace Lace

variable (L : Lace X d)

lemma f_monic (k : ℕ) (j : ℤ) (hz : IsZeroA (L.Z (k+1) (j-1))) :
    (L.f k j).Monic := by
  have h := (L.hf k (j-1)).monic_iff.mpr (hz.eq_from _)
  rwa [sub_add_cancel] at h

lemma g_epic (k : ℕ) (j : ℤ) (hz : IsZeroA (L.Z k (j+1))) :
    (L.g k j).Epic :=
  (L.gh k j).epic_iff.mpr (hz.eq_to _)

lemma f_epic (k : ℕ) (j : ℤ) (hz : IsZeroA (L.Z (k+1) j)) :
    (L.f k j).Epic :=
  (L.fg k j).epic_iff.mpr (hz.eq_to _)


lemma forward (b : ℤ) (hz : ∀ j, IsZeroA (L.Z 0 j)) (k : ℕ)
    (hx : ∀ i < k, ∀ j ≥ b, IsZeroA (X i j)) :
    ∀ j ≥ b, IsZeroA (L.Z k j) := by
  induction k with
  | zero => exact fun j _ => hz j
  | succ k ih =>
    intro j hj
    exact epi_zero (L.g_epic k j (ih (fun i hi => hx i (by omega)) _ (by omega)))
      (hx k (by omega) j hj)

lemma backward (b : ℤ) (hz : ∀ j, IsZeroA (L.Z n j))
    (hx : ∀ i, ∀ j ≤ b, IsZeroA (X i j)) {k : ℕ} (h : k ≤ n) :
    ∀ j ≤ b, IsZeroA (L.Z k j) := by
  induction h using Nat.decreasingInduction with
  | self => exact fun j _ => hz j
  | of_succ k _ ih =>
    intro j hj
    exact (L.f_monic _ j (ih _ (by omega))).cancel.mp
      (((hx _ j hj).eq_to _).trans ((hx _ j hj).eq_to _).symm)


lemma ker_g (ex : ExactChain d) (k : ℕ) :
    (L.g k 0).ker = (d k).ker := by
  apply le_antisymm
  · rw [← L.edge, Mor.ker_seq]
    exact Mor.ker_le_pull ..
  · cases k with
    | zero => rw [ex.monic.ker]; exact bot_le
    | succ k =>
      rw [← (ex.exact k).range, ← (L.fg _ _).range, ← L.edge, Mor.range_seq,
        ← Mor.push_top (L.f _ _)]
      exact Mor.push_mono _ le_top

lemma f_monic_next (ex : ExactChain d) (k : ℕ) (e : (L.g k 0).Epic) :
    (L.f (k+1) 0).Monic := by
  rw [Mor.monic_iff_ker]
  apply e.pull_injective
  rw [← Mor.ker_seq, L.edge, Mor.pull_bot, L.ker_g ex]


lemma concentrate (ex : ExactChain d) (hz : ∀ j, IsZeroA (L.Z 0 j)) (k : ℕ)
    (hx : ∀ i < k, ∀ j ≠ 0, IsZeroA (X i j)) :
    (∀ j ≠ 0, IsZeroA (L.Z k j)) ∧ (∀ j, (L.f k j).Monic) := by
  have triv_monic i j (h : IsZeroA (L.Z i j)) : (L.f i j).Monic :=
    Mor.monic_iff.mpr fun x _ => h.all_eq_zero x
  induction k with
  | zero => exact ⟨fun j _ => hz j, fun _ => triv_monic _ _ (hz _)⟩
  | succ k ih =>
    have mono := (ih (fun i hi => hx i (by omega))).2
    have epi j := (L.gh k j).epic_iff.mpr ((L.hf k j).monic_iff.mp (mono _))
    have van j (hj : j ≠ 0) := epi_zero (epi j) (hx k (by omega) j hj)
    refine ⟨van, fun j => ?_⟩
    rcases eq_or_ne j 0 with rfl|hj
    · exact L.f_monic_next ex k (epi 0)
    · exact triv_monic _ _ (van _ hj)

end Lace

namespace Laced

theorem exact (l : Laced n X d) (hx : ∀ i, ∀ j ≠ 0, IsZeroA (X i j)) :
    ExactChain d := by
  obtain ⟨L, hz, ht⟩ := l
  have left i : IsZeroA (L.Z i (-1)) :=
    L.backward (-1) (ht (n+i+1) (by omega)) (fun i j hj => hx i j (by omega))
      (by omega) _ le_rfl
  have right i : IsZeroA (L.Z i 1) :=
    L.forward 1 hz i (fun i _ j hj => hx i j (by omega)) _ le_rfl
  exact ExactChain.of_short (hz 0) (fun i =>
    ⟨L.f_monic i 0 (left _), L.fg i 0, L.g_epic i 0 (right _)⟩) L.edge

theorem last (l : Laced n X d) (b : ℤ)
    (hx : ∀ i < n, ∀ j ≥ b, IsZeroA (X i j)) :
    ∀ j ≥ b, IsZeroA (X n j) := by
  obtain ⟨L, hz, ht⟩ := l
  exact fun j hj => epi_zero (L.f_epic _ _ (ht _ (by omega) _)) (L.forward b hz n hx j hj)

theorem last_concentrate (l : Laced n X d) (ex : ExactChain d)
    (hx : ∀ i < n, ∀ j ≠ 0, IsZeroA (X i j)) :
    ∀ j ≠ 0, IsZeroA (X n j) := by
  obtain ⟨L, hz, ht⟩ := l
  exact fun j hj => epi_zero (L.f_epic _ _ (ht _ (by omega) _)) ((L.concentrate ex hz n hx).1 j hj)

end Laced
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
