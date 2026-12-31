module

public import OAI.NumberTheory.Langlands.Tensor.Price
public import Mathlib.Topology.Order.WithTop
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! # Pointwise topology and order on prices -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Zero K]

instance : PartialOrder (Price X K) :=
  inferInstanceAs (PartialOrder (Test X K → WithBot ℝ))

theorem le_iff {p q : Price X K} :
    p ≤ q ↔ ∀ ⦃α : Type⦄ [Finite α] (A : Format X α) (t : α → K),
      p.eval A t ≤ q.eval A t :=
  ⟨fun h _ _ _ _ => h _, fun h => Test.ind (fun A t => h A t)⟩

instance : TopologicalSpace (Price X K) :=
  inferInstanceAs (TopologicalSpace (Test X K → WithBot ℝ))

instance : MeasurableSpace (Price X K) := borel _

instance : BorelSpace (Price X K) := ⟨rfl⟩

instance : OrderClosedTopology (Price X K) := (inferInstance : OrderClosedTopology (Test X K → WithBot ℝ))

theorem continuous_iff {Z : Type*} [TopologicalSpace Z] {f : Z → Price X K} :
    Continuous f ↔ ∀ ⦃α : Type⦄ [Finite α] (A : Format X α) (t : α → K),
      Continuous (fun z => (f z).eval A t) :=
  continuous_pi_iff.trans ⟨fun h _ _ _ _ => h _, fun h => Test.ind (fun A t => h A t)⟩

@[fun_prop]
theorem continuous_eval {α : Type} [Finite α] (A : Format X α) (t : α → K) :
    Continuous (fun p : Price X K => p.eval A t) :=
  continuous_iff.mp continuous_id A t

end OAI.NumberTheory.Langlands.Tensor.Price
