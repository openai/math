module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Delivery.Payload
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.FullPrice

/-!
# Delivery objective for pulse production

For any armed web of meters, with rational desk covering the
coefficient field desk, and the chain full-price law in zoom.
Always use the anchor as zoom digit place. Quantities match
the proposed downstream `Certified`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField Real Filter

/-- API of the pulse construction. -/
def Production : Prop :=
  ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ R in atTop, ∀ K : GField, ∀ᶠ k : ℕ in atTop,
    ∀ (W : Web) [FineWeb W] (S : Desk W K) (T : Desk W ⊥)
      (J : Band K.G) (s M H : ℝ) (n : ℕ),
      let u := exp s
      let v := V K R M
      let B := n * W.L / k
      S.Armed → T.High → T.Covers S →
      Chain.FullPrice (W.B W.z) W.p →
      W.R = R → 0 < W.c → W.δ = δ R H → 29 ≤ (W.p : ℕ) →
      J ≤ Band.Ico (s - 1/8) s → J.PiecesLE M → S.Allows J →
      1 ≤ M → v ≤ R → k ≤ n → B ≤ R →
      R*k*u / 4 ≤ H*W.c → H*W.c ≤ 4*R*k*u →
      Delivery S J H k n n
        (B * J.cost + C * K.d * u * (v + log R ^ 8)) ∧
      ∀ r : ℕ, r ≤ n → k ≤ r → r * W.L / k + C*v ≤ B →
        Delivery S J H k n r
          ((r * W.L / k + C*v)*J.cost + K.d * u / R^2)

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
