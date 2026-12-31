module

public import OAI.NumberTheory.Langlands.WDPurity

/-!
# Sharpness witness for the bound on degree
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

noncomputable section

open WeilDegree

variable (k W : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

def Witness (n : ℕ) : Prop :=
  ∃ X Y : WD k W, X.Pure 0 ∧ Y.Pure 0 ∧ X.r.dim = n ∧ Y.r.dim = n ∧
    X.N = 0 ∧ Y.N = 0 ∧ X.r.ρ (frob W ^ n) = 1 ∧ Y.r.ρ (frob W ^ n) = 1 ∧
    (∀ g : W, 0 < deg g → deg g < n →
      ∃ e : X ≃ₗ[k] Y, ∀ x, e (X.r.ρ g x) = Y.r.ρ g (e x)) ∧ ¬ X.Iso Y
