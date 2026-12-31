module

public import OAI.NumberTheory.Langlands.Tensor.ScoresAPI

/-!
# Comparison of scored prices

Transfers pointwise domination on arrays coming from a common ring.
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X R K L : Type} [Field K] [Field L] {p : Price X K} {q : Price X L}

/-- Sector criterion on the same site set. -/
theorem ScoreLaw.sector_id {τ} (hp : p.ScoreLaw τ)
    {α} [Finite α] {A : Format X α} (t : α → K) {σ} (hσ : A.LocalSum σ)
    (c : WithBot ℝ) :
    p.score A t σ ≤ c ↔
      ∀ {ι} [Finite ι] [Nonempty ι] (j : ι → α),
        p.eval (Format.pi fun _ : ι => A)
            ((A.sector j).indicator fun k => ∏ᶠ i, t (k i)) +
          ↑(∑ᶠ i, σ (j i)) ≤ (Nat.card ι : WithBot ℝ) * c := by
  have e : A.map id = A := by
    ext x i j
    simp only [Format.map_eqAt, id_eq, forall_eq]
  simpa only [e] using hp.sector id t hσ c

variable [CommSemiring R]

theorem ind_finprod_comp (f : R →+* K) {α ι : Type} [Finite ι] (t : α → R) (P : Set (ι → α)) :
    (P.indicator fun k => ∏ᶠ i, (f ∘ t) (k i)) =
      f ∘ P.indicator (fun k => ∏ᶠ i, t (k i)) := by
  let := Fintype.ofFinite ι
  funext k
  by_cases h : k ∈ P <;> simp [h, finprod_eq_prod_of_fintype]

theorem Law.score_le_of_ring [ScoreAPI] {τ υ} (hp : p.Law τ) (hq : q.Law υ)
    (f : R →+* K) (g : R →+* L)
    (he : ∀ {α} [Finite α] (A : Format X α) (t : α → R),
      p.eval A (f ∘ t) ≤ q.eval A (g ∘ t))
    {α} [Finite α] {A : Format X α} (t : α → R) {σ} (hσ : A.LocalSum σ) :
    p.score A (f ∘ t) σ ≤ q.score A (g ∘ t) σ := by
  apply (hp.score.sector_id _ hσ _).mpr
  intro ι _ _ j
  have h := (hq.score.sector_id (g ∘ t) hσ _).mp le_rfl j
  rw [ind_finprod_comp] at h ⊢
  exact (add_le_add (he _ _) le_rfl).trans h

end OAI.NumberTheory.Langlands.Tensor.Price
