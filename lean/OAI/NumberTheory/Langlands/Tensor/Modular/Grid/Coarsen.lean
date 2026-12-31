module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Grid.Blocked

/-!
# Merging small blocks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Grid

variable {n : ℕ}

namespace Coarsen

open Finset

private def colors (χ : Fin n → Fin n) := univ.image χ

private theorem color (χ : Fin n → Fin n) (i) : χ i ∈ colors χ :=
  mem_image_of_mem χ (mem_univ i)

private def mass (χ : Fin n → Fin n) (c) := #{i | χ i = c}

private def Factors (χ ψ : Fin n → Fin n) := ∀ i j, χ i = χ j → ψ i = ψ j

private theorem merge {χ : Fin n → Fin n} {c d} (hc : c ∈ colors χ)
    (hd : d ∈ colors χ) (hne : d ≠ c) :
    ∃ ψ, Factors χ ψ ∧ #(colors ψ) < #(colors χ) ∧
      colors ψ ⊆ (colors χ).erase c ∧
      ∀ e ∈ colors ψ,
        mass χ e ≤ mass ψ e ∧
        mass ψ e ≤ mass χ e + (if e = d then mass χ c else 0) := by
  let ψ (i) := if χ i = c then d else χ i
  have range : colors ψ ⊆ (colors χ).erase c := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    unfold ψ
    split
    · exact mem_erase.mpr ⟨hne, hd⟩
    · exact mem_erase.mpr ⟨by assumption, color χ i⟩
  refine ⟨ψ, fun i j h => by simp only [ψ, h],
    (card_le_card range).trans_lt (card_erase_lt_of_mem hc), range,
    fun e he => ⟨?_, ?_⟩⟩
  · have ne := (mem_erase.mp (range he)).1
    apply card_le_card
    intro i hi
    simp [ψ, (mem_filter.mp hi).2, ne]
  · split
    · refine (card_le_card ?_).trans (card_union_le _ _)
      intro i hi
      have eq := (mem_filter.mp hi).2
      unfold ψ at eq
      split at eq
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, by assumption⟩)
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, eq⟩)
    next ne =>
      rw [add_zero]
      apply card_le_card
      intro i hi
      have eq := (mem_filter.mp hi).2
      unfold ψ at eq
      split at eq
      · exact (ne eq.symm).elim
      · exact mem_filter.mpr ⟨mem_univ _, eq⟩

private theorem balance {B N : ℕ} (b : N+N ≤ B) (large : N ≤ n)
    (χ : Fin n → Fin n) (h : ∀ c ∈ colors χ, mass χ c ≤ B) :
    ∃ ψ, Factors χ ψ ∧ ∀ c ∈ colors ψ, mass ψ c ∈ Set.Icc N (B+N) := by
  by_cases every : ∀ c ∈ colors χ, N ≤ mass χ c
  · exact ⟨χ, fun _ _ => id, fun c hc =>
      ⟨every c hc, (h c hc).trans (Nat.le_add_right ..)⟩⟩
  push Not at every
  obtain ⟨c, hc, small⟩ := every
  obtain ⟨i, hi⟩ : ∃ i, χ i ≠ c := by
    by_contra! all
    have : mass χ c = n := by simp [mass, all]
    omega
  obtain ⟨d, hd, minim⟩ := exists_min_image ((colors χ).erase c) (mass χ)
    ⟨_, mem_erase.mpr ⟨hi, color χ i⟩⟩
  obtain ⟨ne, hd'⟩ := mem_erase.mp hd
  obtain ⟨ψ, fact, less, sub, moves⟩ := merge hc hd' ne
  have bound e he := h e (mem_erase.mp (sub he)).2
  rcases le_total (mass χ d) N with tiny|enough
  · -- Two small colors merged; go on.
    have next_bound e he := (moves e he).2.trans (show _ ≤ B by
      have := bound e he
      split
      · subst e; omega
      · omega)
    obtain ⟨z, g, hz⟩ := balance b large ψ next_bound
    exact ⟨z, fun i j hij => g i j (fact i j hij), hz⟩
  · -- Only one small color left; this last merge may exceed B.
    refine ⟨ψ, fact, fun e he =>
      ⟨le_trans (enough.trans (minim e (sub he))) (moves e he).1,
        (moves e he).2.trans (add_le_add (bound e he) ?_)⟩⟩
    split <;> omega
termination_by #(colors χ)

theorem batch {b N : ℕ} {χ : Fin n → Fin n}
    (pos : 0 < N) (large : N ≤ n) (fine : Fine χ b) :
    ∃ p : Batch n, p.Coarser χ ∧ ∀ j, p.size j ∈ Set.Icc N (max b (N+N) + N) := by
  have h c : mass χ c ≤ max b (N+N) := by
    apply le_trans _ (le_max_left ..)
    simpa only [mass, Nat.card_eq_fintype_card, Fintype.card_subtype] using fine c
  obtain ⟨ψ, fact, ok⟩ := balance (le_max_right ..) large χ fun c _ => h c
  let q (i) : ↥(colors ψ) := ⟨ψ i, color ψ i⟩
  let size j := Fintype.card {i // q i = j}
  have sizes j : size j ∈ Set.Icc N (max b (N+N) + N) := by
    have : size j = mass ψ j := by
      unfold size mass
      rw [Fintype.card_subtype]
      congr 1
      ext i
      simp [Subtype.ext_iff, q]
    rw [this]; exact ok j j.2
  let p : Batch n := {
    J := ↥(colors ψ)
    size
    pos := fun j => pos.trans_le (sizes j).1
    pack := (Equiv.sigmaCongrRight fun j => (Fintype.equivFin {i // q i = j}).symm).trans
      (Equiv.sigmaFiberEquiv q)
  }
  exact ⟨p, fun i j hij => show q i = q j from Subtype.ext (fact _ _ hij), sizes⟩

end Coarsen
end OAI.NumberTheory.Langlands.Tensor.Modular.Grid
