module

public import OAI.NumberTheory.Langlands.PhaseData.Regular
import Mathlib.Tactic.Linarith

/-!
# Thinning with a contact bound

This implements (and slightly sharpens in one respect) the contact averaging of
P7 budget-labels and weighted §§marker selection. For a fraction `j/k` on each occupied row,
one obtains a contact bound per label multiplied by `2*j/k`, not merely this bound
on average over each row. We minimize total contact and consider swap of a single label.
This per-label version makes it easy to apply binary contact estimates on stacks.

This is a finite argument on any rows with nonnegative symmetric contacts vanishing off-row.
-/

namespace OAI.NumberTheory.Langlands.PhaseData

variable {G : Type*} {P : PhaseData G} {S : Finset G} {b : ℝ}

private noncomputable def charge (P : PhaseData G) (T : Finset G) : ℝ :=
  ∑ g ∈ T, ∑ h ∈ T, P.contact g h

private theorem charge_insert [DecidableEq G] (hP : P.Valid) (g : G) (U : Finset G)
    (hu : g ∉ U) :
    charge P (insert g U) = 2 * (∑ h ∈ U, P.contact g h) + charge P U := by
  simp only [charge, Finset.sum_insert hu, hP.contact_self, zero_add, Finset.sum_add_distrib]
  have hsymm : ∑ h ∈ U, P.contact h g = ∑ h ∈ U, P.contact g h :=
    Finset.sum_congr rfl fun _ _ => hP.contact_symm ..
  rw [hsymm, two_mul, add_assoc]

private theorem thin_set (hP : P.Valid) (hb : P.ContactLE S b)
    {j : ℕ} (hj : j ≤ S.card) :
    ∃ T ⊆ S, T.card = j ∧ P.ContactLE T (2 * j * b / S.card) := by
  classical
  obtain ⟨T, ht, hmin⟩ :=
    Finset.exists_min_image _ (charge P) (Finset.powersetCard_nonempty.mpr hj)
  obtain ⟨ht, hcard⟩ := Finset.mem_powersetCard.mp ht
  refine ⟨T, ht, hcard, ?_⟩
  intro g hg
  let c (h : G) := ∑ k ∈ T, P.contact h k
  -- Swapping out g cannot decrease the charge.
  have hswap (h : G) (hh : h ∈ S \ T) : c g ≤ c h := by
    obtain ⟨hhS, hhT⟩ := Finset.mem_sdiff.mp hh
    let U := T.erase g
    have hu : U ⊆ T := Finset.erase_subset ..
    have hu' : insert g U = T := Finset.insert_erase hg
    have hgU : g ∉ U := Finset.notMem_erase _ _
    have hhU : h ∉ U := fun hU => hhT (hu hU)
    have hcomp : charge P (insert g U) ≤ charge P (insert h U) := by
      rw [hu']
      apply hmin
      refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
      · exact Finset.insert_subset hhS (hu.trans ht)
      · rw [Finset.card_insert_of_notMem hhU, ← Finset.card_insert_of_notMem hgU, hu', hcard]
    rw [charge_insert hP _ _ hgU, charge_insert hP _ _ hhU] at hcomp
    unfold c
    rw [← hu', Finset.sum_insert hgU, Finset.sum_insert hgU, hP.contact_self]
    linarith only [hcomp, hP.contact_nonneg h g]
  have hd : (0 : ℝ) < S.card := by
    exact_mod_cast Finset.card_pos.mpr ⟨g, ht hg⟩
  have hcol (R : Finset G) (hR : R ⊆ S) (k) (hk : k ∈ T) :
      ∑ h ∈ R, P.contact k h ≤ b :=
    (Finset.sum_le_sum_of_subset_of_nonneg hR
       (fun _ _ _ => hP.contact_nonneg ..)).trans (hb _ (ht hk))
  rw [le_div_iff₀ hd]
  calc
    c g * S.card = ∑ _h ∈ S, c g := by simp [mul_comm]
    _ = (∑ _h ∈ S \ T, c g) + (∑ _h ∈ T, c g) := (Finset.sum_sdiff ht).symm
    _ ≤ (∑ h ∈ S \ T, c h) + (∑ _h ∈ T, b) :=
      add_le_add (Finset.sum_le_sum hswap)
        (Finset.sum_le_sum fun _ _ => hcol _ ht _ hg)
    _ ≤ (∑ _k ∈ T, b) + (∑ _h ∈ T, b) := by
      gcongr
      unfold c
      rw [Finset.sum_comm]
      exact Finset.sum_le_sum fun k hk => by
        simpa only [hP.contact_symm k] using hcol (S \ T) Finset.sdiff_subset _ hk
    _ = _ := by simp [hcard, two_mul, add_mul]

/-- Thin each occupied row from `k` labels to `j` labels. -/
public theorem Regular.exists_thins (hP : P.Valid) {f k j : ℕ} (hs : P.Regular S f k)
    (hb : P.ContactLE S b) (hj : j ≤ k) :
    ∃ T, P.Thins S T j ∧ P.ContactLE T (2 * j * b / k) := by
  classical
  have hrow (r : P.Row) :
      ∃ Y ⊆ P.fiber S r,
        ((P.fiber S r).Nonempty → Y.card = j) ∧ P.ContactLE Y (2 * j * b / k) := by
    by_cases hr : (P.fiber S r).Nonempty
    · have h : P.ContactLE (P.fiber S r) b := by
        intro g hg
        obtain ⟨hgS, rfl⟩ := mem_fiber.mp hg
        rw [sum_contact_fiber hP]
        exact hb g hgS
      rw [← hs.count hr] at hj ⊢
      obtain ⟨Y, hy, hc, hb'⟩ := thin_set hP h hj
      exact ⟨Y, hy, fun _ => hc, hb'⟩
    · exact ⟨∅, Finset.empty_subset _, fun h => (hr h).elim,
        fun _ hg => (Finset.notMem_empty _ hg).elim⟩
  choose Y hy hc hb' using hrow
  let T := S.filter fun g => g ∈ Y (P.row g)
  have hf (r : P.Row) : P.fiber T r = Y r := by
    ext g
    simp only [mem_fiber, T, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, hg⟩, rfl⟩
      exact hg
    · intro hg
      obtain ⟨hgS, rfl⟩ := mem_fiber.mp (hy r hg)
      exact ⟨⟨hgS, hg⟩, rfl⟩
  refine ⟨T, ⟨Finset.filter_subset .., ?_⟩, ?_⟩
  · intro r hr
    rw [hf]
    exact hc r hr
  · intro g hg
    rw [← sum_contact_fiber hP, hf]
    exact hb' _ _ (Finset.mem_filter.mp hg).2

end OAI.NumberTheory.Langlands.PhaseData
