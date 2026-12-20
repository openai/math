module

public import OAI.NumberTheory.ShaFiniteness.Tensor.Interface

/-!
# Model selection interface
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Tensor
open OAI.NumberTheory.HeckeWeil.AR Ops Filter Topology

variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

/-- Structure of a tensor model, prior to homogenization. -/
structure Pre (s : Site w B) where
  block : BlockSystem s.L
  ch_on {A x} : s.meter.Ch A x → block.On A x
  price_on {A} {x : V → s.X} : (∀ v, s.meter.Ch A (x v)) → block.On A (s.price x)
  price_add {A D : Set ℕ} (h : Disjoint A D) {x y : V → s.X}
      (hx : ∀ v, s.meter.Ch A (x v)) (hy : ∀ v, s.meter.Ch D (y v)) :
    s.price (fun v => cadd (x v) (y v)) = cadd (s.price x) (s.price y)
  tensor : s.meter.Tensor

/-- Ability to choose model with product property and surviving budgets. -/
def Selection {M : Type*} (s : M → Site w B) : Prop :=
  ∀ g : ℕ → (B → ℝ) → ℝ, (∀ n, IsFee (g n)) →
    (∃ m : M, ∀ n, g n (s m).budget ≤ 1) →
    ∃ m : M, Nonempty (Pre (s m)) ∧ ∃ᶠ n in atTop, g n (s m).budget ≤ 2

end Tensor
end OAI.NumberTheory.ShaFiniteness
