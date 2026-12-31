module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer.Tune

/-! Positive calls, levies and bills. -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer

variable {S : Type} [Fintype S]

lemma levy_pos (d : ℕ) {g : ℝ} (hg : 0 < g) : 0 < levy d g := by
  unfold levy; positivity

lemma weight_pos (d : ℕ) {s : S → ℝ} (hs : ∀ k, 0 < s k) : 0 < weight d s :=
  Finset.prod_pos fun _ _ ↦ levy_pos d (hs _)

lemma decay_pos (s : S → ℝ) : 0 < decay s :=
  Finset.prod_pos fun _ _ ↦ Real.exp_pos _

namespace Tune

open scoped Classical

variable (t : Tune S)

lemma price_nonneg (u) : 0 ≤ t.price u :=
  t.empty.symm.trans_le (t.mono (Finset.empty_subset u))

lemma volume_nonneg : 0 ≤ t.volume :=
  t.price_nonneg _

lemma raise_nonneg (P s) : 0 ≤ t.raise P s :=
  sub_nonneg.mpr <| t.mono <| Finset.subset_insert ..

lemma cover_family {u} {α : Type*} [Fintype α] (x : α → S → ℝ)
    (hc : ∀ s ∈ u, ∃ i, x i ≤ s) :
    t.price u ≤ ∑ i, t.price {x i} := by
  have hh : ∀ s ∈ u, ∃ v ∈ Finset.univ.image x, v ≤ s := by
    intro s hs; obtain ⟨i,hi⟩ := hc s hs
    exact ⟨x i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hi⟩
  exact (t.cover hh).trans (Finset.sum_image_le_of_nonneg (fun _ _ ↦ t.price_nonneg _))

end Tune

variable {I : Type*} {L : I → Type} [∀ i, Fintype (L i)]
  {d : ℕ} {δ : ℝ} {G : Finset ℝ}

lemma Pitch.cheap_nonneg (p : Pitch) (he : 0 < δ)
    (hg : ∀ g ∈ G, 0 < g) {hG} : 0 ≤ p.cheap d δ G hG :=
  Finset.le_inf' hG _ fun g h ↦ mul_nonneg (levy_pos d (hg g h)).le (mul_nonneg
    (Real.exp_pos _).le (sub_nonneg.mpr (p.anti (le_add_of_nonneg_right he.le))))

lemma bill_nonneg (p : (i : I) → L i → S → Pitch) (he : 0 < δ) {hG}
    (hg : ∀ g ∈ G, 0 < g) (i : I) : 0 ≤ bill d p δ G hG i :=
  Finset.expect_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ Pitch.cheap_nonneg _ he hg

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal.Singer
