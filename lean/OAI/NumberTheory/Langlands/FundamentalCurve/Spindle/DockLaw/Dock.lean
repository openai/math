module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleNozzle
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Law

/-!
# Realize nozzles by ports

Also degree recovery and cost reset for ports.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open ArithmeticIntersections Filter Topology
open scoped Ac

variable {I : Type} {R : Arith} [R.NeutralTensor]
variable [Serre.Available.{0}]
variable {G : Type} [Group G]

/-- Dock correspondence, recovery and reset. Intended to hold for the
same window as `Law`. -/
structure DockLaw (U : UFrame I) (D : R.wires.SubRightAct (TimeGroup G)) : Prop where
  dock : ∃ F : ∀ X : Clear U R, Nozzle D X → Port D X → Prop,
    (∀ {X} (n : Nozzle D X), n.Valid → ∃ a, F X n a) ∧
    (∀ X, F X (.idle D X) (.idle D X)) ∧
    (∀ {X n a}, F X n a → ∀ {z r}, Pace U z r → F X (n.move z) (a.move z)) ∧
    (∀ {X Y n m a b}, F X n a → F Y m b → F _ (n.tensor m) (a.tensor b)) ∧
    (∀ {X n a}, F X n a → n.Valid → a.Valid ∧ a.c = n.c ∧ a.d = n.d)
  total {X : Clear U R} (a : Port D X) : a.Valid →
    Tendsto (fun i => a.score i ⊤) U.f (𝓝 (a.d ⊤))
  recover {X : Clear U R} (a : Port D X) : a.Valid →
    ∀ K, ∃ s : ∀ i, (a.paint i).Cut,
      (rawPlan U R).sub (amber U R X) (fun i => (a.label i).pull (s i)) = K ∧
      Tendsto (fun i => a.score i (s i)) U.f (𝓝 (a.d K))
  reset {X : Clear U R} (a : Port D X) (c : I → ℝ) {r : ℝ} :
    a.Valid → Tendsto (c - a.c) U.f (𝓝 r) →
    (a.reset c).Valid ∧ ∀ K, (a.reset c).d K = a.d K + ↑(r * rk K)

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
