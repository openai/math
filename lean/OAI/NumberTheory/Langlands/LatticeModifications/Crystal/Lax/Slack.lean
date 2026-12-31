module

public import OAI.NumberTheory.Langlands.LatticeModifications.Crystal

/-!
# Slack for frame tolerances
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal

/-- t has slack compared to s. -/
structure Lax (s t : Tolerance) : Prop where
  e : s.ε < t.ε
  d : t.δ < s.δ
  n : s.N ≤ t.N

namespace Lax

variable {s t u : Tolerance}

lemma trans (h : Lax s t) (g : Lax t u) : Lax s u where
  e := h.e.trans g.e
  d := g.d.trans h.d
  n := h.n.trans g.n

lemma middle (h : Lax s t) : ∃ a, Lax s a ∧ Lax a t := by
  obtain ⟨a, lo, hi⟩ := exists_between h.e
  obtain ⟨b, d, e⟩ := exists_between h.d
  exact ⟨⟨a, b, s.N, s.ε_pos.trans lo, t.δ_pos.trans d⟩, ⟨lo, e, le_rfl⟩, hi, d, h.n⟩

variable {ι : Type*} [Fintype ι]

lemma pass (h : Lax s t) {x y : ι → ℝ} {z} (p : Pass s x y z) : Pass t x y z where
  single i hy := (p.single i (hy.trans h.d.le)).trans (add_le_add le_rfl h.e.le)
  bank hi := (p.bank (h.n.trans hi)).trans (add_le_add le_rfl h.e.le)

lemma finite (A : ι → Set Tolerance) (h : ∀ i ε, 0 < ε → ∃ s ∈ A i, s.ε ≤ ε)
    (ε : ℝ) (he : 0 < ε) :
    ∃ t : Tolerance, t.ε ≤ ε ∧ ∀ i, ∃ s ∈ A i, Lax s t := by
  cases isEmpty_or_nonempty ι with
  | inl => exact ⟨⟨ε, ε, 0, he, he⟩, le_rfl, fun i => isEmptyElim i⟩
  | inr =>
    choose s hs hlo using fun i => h i (ε/2) (half_pos he)
    obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ (fun i => (s i).δ) Finset.univ_nonempty
    refine ⟨⟨ε, (s j).δ/2, Finset.univ.sup (fun i => (s i).N), he, half_pos (s j).δ_pos⟩,
      le_rfl, fun i => ⟨s i, hs i, lt_of_le_of_lt (hlo i) (half_lt_self he), ?_, ?_⟩⟩
    · exact lt_of_lt_of_le (half_lt_self (s j).δ_pos) (hj i (Finset.mem_univ i))
    · exact Finset.le_sup (f := fun i => (s i).N) (Finset.mem_univ i)

end Lax

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal
