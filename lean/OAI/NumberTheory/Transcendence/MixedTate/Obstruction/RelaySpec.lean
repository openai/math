module

public import OAI.NumberTheory.Transcendence.Tensor.Price

/-!
# One-station midpoint relay for the chain obstruction

A station index ranges over `I`. Its placement is one of two endpoints,
and we want it at the midpoint.

An integral identity that transfers this index to the midpoint:
adding up the branches gives identity times a wire. The wire can be
enormous. Frobenius norm and price bounds for branches are *relative*
to this wire. The price bound is averaged over the two input placements,
so that many stations can be relayed and then a placement chosen.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay

open Tensor

structure Device (U : ℕ) (I : Type) [Fintype I] where
  C : Type
  [finC : Fintype C]
  [addC : AddCommGroup C]
  binary : ∀ x : C, x + x = 0
  Branch : Type
  [fin : Fintype Branch]
  [ne : Nonempty Branch]
  size : bits Branch ≤ (U : ℝ) ^ 2
  T : Branch → (I × I) × (C × C) → ℤ
  sum : ∑ i, T i = tmul (wire I ℤ) (wire C ℤ)
  energy (i) : ∑ x, ‖(T i x : ℂ)‖ ^ 2 ≤
    (2 : ℝ) ^ ((U : ℝ) ^ 100) * Fintype.card C
  price (i) (u : Bool → Plane) (y : Plane)
    (mid : ∀ b, dist (u b) y = dist (u false) (u true) / 2)
    (diam : dist (u false) (u true) ≤ 10) :
    ∃ w : Bool → ℝ,
      (w false + w true) / 2 ≤ dist (u false) (u true) * bits C + (U : ℝ) ^ 2 ∧
      ∀ b, TP ((Layout.wire (u b) y I).prod (Layout.wire (u false) (u true) C))
        (fun x => (T i x : ℂ)) (w b)

attribute [instance] Device.finC Device.addC Device.fin Device.ne

def Principle : Prop :=
  ∀ U : ℕ, 10^8 ≤ (U : ℝ) → ∀ (I : Type) [Fintype I],
    Fintype.card I = 2^(U^30) → Nonempty (Device U I)

end OAI.NumberTheory.Transcendence.MixedTate.Obstruction.Relay
