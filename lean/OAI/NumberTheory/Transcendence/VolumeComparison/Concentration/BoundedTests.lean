module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Concentration.ArbitraryBranch
public import OAI.NumberTheory.Transcendence.VolumeComparison.PriceSelection.SamplingCondition
public import OAI.NumberTheory.Transcendence.VolumeComparison.TickLevel

/-!
# A bounded fleet of tests
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Concentration

open Puiseux PeriodBounds ExactCosts MeasureTheory
open scoped EmbeddingLaw OAI.Analysis.Harmonic

attribute [local instance] archProb

def postage (N Q τ : ℝ) : ℝ := 2 + Q * invoice N / τ

theorem postage_pos {N Q τ : ℝ} (hq : 0 ≤ Q) (ht : 0 < τ) : 0 < postage N Q τ := by
  have := invoice_pos N
  unfold postage
  positivity

variable {J K : Type} [Field K] [NumberField K] [Fintype J]
  {e : J → ℕ+} {s : GrowthBudget K e} {S : J → ℝ}
variable {d : Level} {N Q τ P X : ℝ}

theorem postage_le (hs : 0 ≤ S)
    (hr : 1/d.k + s.delta d.lam d.R S ≤ X)
    (ht : 0 < τ) (hp : 1 ≤ P) (hq : 0 ≤ Q) :
    2 * s.delta d.lam d.R S + Q * (s.rate d N S 1 / (τ/P)) ≤
      postage N Q τ * P * X := by
  have hn := invoice_pos N
  have hd := s.delta_nonneg d.lam_pos.le d.R_pos.le hs
  have h : s.delta d.lam d.R S ≤ X :=
    le_trans (le_add_of_nonneg_left (by have := d.k_pos; positivity)) hr
  unfold GrowthBudget.rate postage
  calc
    _ ≤ (2*P)*X + Q * (invoice N * (1*X) / (τ/P)) := by
      have : 2 ≤ 2*P := by linarith
      gcongr
    _ = _ := by field_simp

variable [MeanEstimate] {V : Set RPlace} (r : Roof K V)

theorem flotilla
    (A : Set (K →+* ℂ)) (a : Finset (Regatta J K))
    (hs : ∀ j, 0 < S j) (hq : (a.card : ℝ) ≤ Q)
    (hr : 1/d.k + s.delta d.lam d.R S ≤ X)
    (hb : ∀ t ∈ a, t.Ready d N S s)
    (hi : ∀ t ∈ a, ∀ σ ∈ A, s.Good S 1 none σ → t.T.Inert e S σ)
    (ht : 0 < τ) (hp : 1 ≤ P) :
    HP (paint d r) (postage N Q τ * P * X)
      (fun z => z.1.1 ∈ A → s.Good S 1 none z.1.1 ∧
        ∀ t ∈ a, Sure d r t.T e S (τ*d.R/P) z) := by
  have h := HP.ball_const a fun t hta => active r (hb t hta)
    {σ | σ ∈ A ∧ s.Good S 1 none σ} (fun _ hz => hz.2)
    (fun _ hz => hi t hta _ hz.1 hz.2) (by positivity : 0 < τ/P)
  rw [div_mul_eq_mul_div] at h
  refine (((good d r s hs).and h).mono (fun _ hz ha =>
    ⟨hz.1, fun t ht => hz.2 t ht ⟨ha,hz.1⟩⟩)).weaken ?_
  have hs0 : 0 ≤ S := fun j => (hs j).le
  refine le_trans ?_ (postage_le hs0 hr ht hp ((Nat.cast_nonneg _).trans hq))
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hq
    (div_nonneg (s.rate_nonneg hs0 zero_le_one) (by positivity)))

open PriceSelection Filter

variable {Pkt Θ : Type} {k : ℝ} (D : PD K Pkt) (hk : 2 ≤ k) (n : ℕ)
  (a : ℕ → Finset (Regatta J K)) (ss : ℕ → GrowthBudget K e)
  (ph : Θ → J → Circle)

variable (S) in
def ferry (τ P : ℝ) : Ticket D Θ where
  safe _ b z θ :=
    (ss b).Good S 1 none z.1 ∧
    ∀ t ∈ a b, Sure (tickLevel hk n b) D.roof t.T e S (τ * signal k n / P) (z, ph θ)

theorem printed [MeasurableSpace Θ] {μ : Measure Θ} [IsProbabilityMeasure μ]
    (m : MeasurePreserving ph μ (hue J))
    (hs : ∀ j, 0 < S j) (ht : 0 < τ) (hp : 1 ≤ P)
    (h : ∀ᶠ b in D.U,
      ((a b).card : ℝ) ≤ Q ∧
      1/k + (ss b).delta (tick b) (signal k n) S ≤ X ∧
      (∀ t ∈ a b, t.Ready (tickLevel hk n b) N S (ss b)) ∧
      (∀ t ∈ a b, ∀ i, ∀ σ ∈ D.packet i, (ss b).Good S 1 none σ → t.T.Inert e S σ)) :
    (ferry S D hk n a ss ph τ P).Printed μ (postage N Q τ * P * X / D.δ) := by
  intro i
  rw [mul_div_cancel₀ _ D.pos.ne']
  filter_upwards [h] with b hb
  exact (flotilla D.roof _ _ hs hb.1 hb.2.1 hb.2.2.1 (fun t h => hb.2.2.2 t h i)
    ht hp).pull ((MeasurePreserving.id _).prod m)

end OAI.NumberTheory.Transcendence.VolumeComparison.Concentration
