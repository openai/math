module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Point
public import OAI.NumberTheory.Langlands.AG.VDivR.BoundedBy

/-!
# Tube wrapper over a FieldOver
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

variable {G : Ground} {X : Space G.k} {F : FieldOver G}

/-- Clings to the locus, exactly as in Deck.Selection. -/
def Hugs (Z : Set (X F.ring)) (s : Set X.Pt) : Prop :=
  ∀ {A} (x : X A) (f : A), (∀ p, point x p ∈ s → f ∈ p.asIdeal) →
  ∃ c < (1 : ℝ), ∀ g : A ⟶ F.ring, X.map g x ∈ Z →
    ‖(g f : unitBall F.K)‖ ≤ c

lemma hugs {H : GD X} {t : Parameter H} {Z : Set (X F.ring)} {s : Set X.Pt}
    {v : VDivR t} (h : VDivR.BoundedBy v s) {δ : ℝ} (hd : 0 < δ)
    (hv : ∀ x ∈ Z, ∃ (d : ℝ) (hp : 0 < d) (hx : t.val x ≠ 0),
      δ ≤ d * VDivR.eval (F.valEnv hp) x hx v) :
    Hugs Z s := by
  intro A x f hf
  obtain ⟨N,hn,he⟩ := h x f hf
  refine ⟨Real.exp (-(δ / N)), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (div_pos hd hn)), ?_⟩
  intro g hx
  obtain ⟨d,hp,hx,hl⟩ := hv _ hx
  by_cases hz : g f = 0
  · rw [hz]
    change ‖(0 : unitBall F.K)‖ ≤ _
    rw [norm_zero]
    exact Real.exp_nonneg _

  apply (Real.log_le_iff_le_exp (norm_pos_iff.mpr hz)).mp
  rw [le_neg, div_le_iff₀' hn]
  refine hl.trans ?_
  rw [← le_div_iff₀' hp, mul_div_assoc]
  exact he (F.valEnv hp) g _ hz rfl hx

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
