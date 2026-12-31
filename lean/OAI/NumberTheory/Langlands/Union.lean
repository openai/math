module

public import OAI.NumberTheory.Langlands.Finset.Direct
public import OAI.Combinatorics.Langlands.GapSup

/-!
# Ranks and finite indexed joins
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Combinatorics.Langlands Langlands

section

variable {L : Type*} [CompleteLattice L] [Ranked L]
  {ι : Type*} {x y z : ι → L}

lemma gap_iSup [Fintype ι] (x y : ι → L) :
    gap (⨆ i, x i) (⨆ i, y i) ≤ ∑ i, gap (x i) (y i) := by
  simpa only [Finset.sup_univ_eq_iSup] using gap_sup Finset.univ x y

lemma _root_.OAI.NumberTheory.Langlands.iSupIndep.meet [Finite ι] (hx : iSupIndep x) (hy : y ≤ x) (hz : z ≤ x) :
    (⨆ i, y i) ⊓ (⨆ i, z i) = ⨆ i, y i ⊓ z i := by
  cases nonempty_fintype ι
  simpa only [Finset.sup_univ_eq_iSup] using
    (hx.supIndep' Finset.univ).inf_sup_sup (fun i _ => hy i) (fun i _ => hz i)

variable [CutOK L]

lemma rk_iSup_le_sum [Fintype ι] (x : ι → L) :
    rk (⨆ i, x i) ≤ ∑ i, rk (x i) := by
  simpa [Finset.sup_univ_eq_iSup] using Finset.univ.rk_sup_sub_le x

lemma _root_.OAI.NumberTheory.Langlands.iSupIndep.rk_iSup [Fintype ι] (hx : iSupIndep x) :
    rk (⨆ i, x i) = ∑ i, rk (x i) := by
  rw [← Finset.sup_univ_eq_iSup]
  exact (hx.supIndep' _).rk_sup rk_bot

lemma iSupIndep_of_sum_le [Fintype ι] (h : ∑ i, rk (x i) ≤ rk (⨆ i, x i)) :
    iSupIndep x := by
  rw [← Finset.sup_univ_eq_iSup] at h
  exact iSupIndep_iff_supIndep_univ.mpr (Finset.supIndep_of_sum_le_rk_sup rk_bot h)

end

variable {L : Type*} [CompleteLattice L] {ι κ : Type*} {x y : ι → L}

lemma iSup_fiberwise (p : ι → κ) (x : ι → L) :
    (⨆ j : κ, ⨆ i : {i // p i = j}, x i) = ⨆ i, x i :=
  le_antisymm (iSup_le fun _ => iSup_le fun i => le_iSup x i)
    (iSup_le fun i => le_iSup_of_le (p i) (le_iSup (fun k : {i' // p i' = p i} => x k) ⟨i, rfl⟩))

lemma iSup_eq_except (x : ι → L) (i : ι) :
    (⨆ k, x k) = x i ⊔ ⨆ j, ⨆ (_ : j ≠ i), x j := by
  refine le_antisymm (iSup_le fun k => ?_)
    (sup_le (le_iSup _ _) (iSup_le fun _ => iSup_le fun _ => le_iSup _ _))
  by_cases hk : k = i
  · exact hk ▸ le_sup_left
  exact le_sup_of_le_right (le_iSup₂ (f := fun j (_ : j ≠ i) => x j) k hk)

variable [IsModularLattice L]

lemma _root_.OAI.NumberTheory.Langlands.iSupIndep.meet_single (hx : iSupIndep x) (hy : y ≤ x) (i : ι) :
    (⨆ j, y j) ⊓ x i = y i := by
  rw [iSup_eq_except y i, sup_inf_assoc_of_le _ (hy i)]
  rw [((hx i).mono_right (iSup₂_mono fun j _ => hy j)).symm.eq_bot, sup_bot_eq]

lemma _root_.OAI.NumberTheory.Langlands.iSupIndep.fiberwise [Finite ι] (hx : iSupIndep x) (p : ι → κ) :
    iSupIndep fun j : κ => ⨆ i : {i // p i = j}, x i := by
  intro j
  simp only [iSup_subtype]
  have : Disjoint {i | p i = j} {i | p i ≠ j} := disjoint_compl_right
  refine (hx.disjoint_biSup_biSup' this (Set.toFinite _)).mono_right ?_
  exact iSup₂_le fun k hk => iSup₂_le fun i hi =>
    le_iSup₂ (f := fun i (_ : p i ≠ j) => x i) i (hi ▸ hk)

end OAI.NumberTheory.Langlands
