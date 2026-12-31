module

public import OAI.NumberTheory.Langlands.Probe.PricingAPI

/-! Finite testing and budget for all dimensions up to a common bound. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

variable {σ : Type} [Fintype σ] [FundingAPI]

/-- Union of recovery tests near `x`. -/
def queries (n : ℕ) (u : σ → ℂ) (x : σ → ℝ) : Set (σ → ℚ) :=
  {t | (∀ i, |(t i : ℝ) - x i| < 1) ∧
    ∃ g : σ → ℕ, (∀ i, g i ≤ n) ∧ t ∈ (gauge g).tests u x 1 1}

structure Budget (n : ℕ) (u : σ → ℂ) (x : σ → ℝ) (e K : ℝ) : Prop where
  pos : 0 < K
  lower (g : σ → ℕ) : (∀ i, g i ≤ n) → -K ≤ -1/2 - (left g u x + 1)
  upper (g : σ → ℕ) : (∀ i, g i ≤ n) → -1/2+1 + (right g u x + 1) ≤ K
  mass (g : σ → ℕ) : (∀ i, g i ≤ n) →
    (gauge g).recover u x 1 1 * e ≤ K
  cost (g : σ → ℕ) : (∀ i, g i ≤ n) →
    (gauge g).recover u x 1 1 * (2 * e) ≤ K

variable (n : ℕ) (u : σ → ℂ) (x : σ → ℝ)

omit [FundingAPI] in
private lemma finite_deg : Set.Finite {g : σ → ℕ | ∀ i, g i ≤ n} := by
  refine (Set.finite_range (fun g : σ → Fin (n+1) => (fun i => (g i).val))).subset ?_
  intro g h
  exact ⟨fun i => ⟨g i,Nat.lt_succ_of_le (h i)⟩,rfl⟩

lemma finite_queries : (queries n u x).Finite :=
  ((finite_deg n).biUnion
    (fun g _ => ((gauge g).tests u x 1 1).finite_toSet)).subset <| by
    rintro t ⟨_,g,h,m⟩
    exact Set.mem_biUnion h m

lemma budget_exists (e : ℝ) : ∃ K, Budget n u x e K := by
  let c := fun g => (gauge g).recover u x 1 1
  let f := fun g =>
    max (max (-(-1/2 - (left g u x + 1))) (-1/2+1 + (right g u x + 1)))
        (max (c g * e) (c g * (2 * e)))
  obtain ⟨M,hM⟩ := ((finite_deg n).image f).bddAbove
  have b (g : σ → ℕ) (h : ∀ i, g i ≤ n) : f g ≤ max 1 M :=
    le_max_of_le_right (hM ⟨g,h,rfl⟩)
  simp only [f, max_le_iff] at b
  exact ⟨_,lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun g h => neg_le.mpr (b g h).1.1,
    fun g h => (b g h).1.2, fun g h => (b g h).2.1, fun g h => (b g h).2.2⟩

end OAI.NumberTheory.Langlands.Probe
