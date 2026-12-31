module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Hook
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Flex

/-!
# Running with gates and bare cables
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable [Probe.PricingAPI]

/-- Guarantee over the entire schedule, with one constant C. -/
def Dash (r : Schedule) (C : ℝ) : Prop :=
  ∀ {n : ℕ} {X Y : Inn}
    {c : Cable r.G.d X.dial Y.dial}
    {σ : Sonar r.G.d Y.dial}
    {F : X.slot.Coef ⥤ Y.slot.Act}
    {S : X.slot.Act ⥤ Y.slot.Act}
    {β : (X.slot.Γ (r.G.label n) ⋙ F) ⟶ S},
    X.Open r → Y.Open r → c.Live σ r.m → Y.Reporting σ →
    c.Prompt r n → Hook r n c β →
    Smooth r.G S (margin n) ∧
    ∃ D : ℝ, 0 < D ∧
      (∀ {T U : X.slot.Act ⥤ X.slot.Act}
        (α : T ⟶ U), c.Routed α →
        Launch r.G n (Y.port r n) C D S (shortfall α)) ∧
      (∀ η : ℝ, 0 ≤ η → c.Locked r n η → Seeded F c.y →
        Advance r.G n (X.port r (n+1)) (Y.port r n) C D η β ∧
        Flex r.G n (X.port r (n+1)) (Y.port r n) C D η β c.y)

class DashAPI : Prop where
  dash {r : Schedule} : r.OK → ∃ C : ℝ, 1 ≤ C ∧ Dash r C

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
