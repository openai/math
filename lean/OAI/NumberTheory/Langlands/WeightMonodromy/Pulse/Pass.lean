module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Delivery.Payload
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Network
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Hear

/-!
# From delivery to pressure estimate

This interface states a purely meter-theoretic deduction.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

/-- API for proving an estimate by a finite pulse. -/
def Pass : Prop :=
  ∀ {ι : Type} [Finite ι] (N : Network ι) [FineWeb N.web]
    (_ : Network.Law N)
    (K : GField) (S : Desk N.web K)
    (J : Band K.G) (H : ℝ) (k n r : ℕ) (hr : r ≤ n) (E : ℝ),
    S.Ready → 0 < H → k ≤ r → J.span ≤ 1/2 →
    Delivery S J H k n r E →
    Estimate (L := N.relay) S.s N.p J H N.δ k n r hr E

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
