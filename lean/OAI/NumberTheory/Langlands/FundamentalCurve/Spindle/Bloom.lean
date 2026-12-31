module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Cloud
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Coupon
public import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Bloom: stopping output and amplification
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Var Mirror Filter

variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C} {X : C}
variable {Λ I : Type} {x : I → C}

@[instance_reducible]
def Sleeve.amp (l : Sleeve S X) (Y : N) : Sleeve S (X ⊗ₒ S.amp Y) where
  s := l.s.amp Y
  n := l.n
  F := l.F.map (fun u => u.tensor ⊤) (fun _ _ h => Sb.tensor_mono h le_rfl)
    (by simp) (by simp)

@[instance_reducible]
def Negative.pad (r : Negative S x Λ) {J : Type} (f : J → I) (Y : J → N) :
    Negative S (fun j => x (f j) ⊗ₒ S.amp (Y j)) Λ where
  tray j := (r.tray (f j)).amp (Y j)
  tag j := r.tag (f j)

variable [Measured C] [LengthComplete C]

def Ride (b : Album S) (U : UFrame I) (r : Negative S x Λ) (τ : BaseToll Λ) : Prop :=
  ∃ (t : ∀ i, Fin (r.tray i).n → Triple) (w : I → Plane → ℝ),
    (∀ i, ∃ tok : b.Token (r.tray i).s, b.rides tok (r.tray i).F (t i) (w i)) ∧
    (∀ y, Tendsto (fun i => w i y) U.f (nhds 0)) ∧
    ∀ ε > 0, ∀ᶠ i in U.f, ∀ k, ‖r.dot τ i k - t i k‖ < ε

variable [Abel N] [Measured N] (S)

/-- Power obtained using the A stage and stop. -/
structure Bloom : Prop where
  born (b : Album S) : b.Valid → b.Loaded →
    ∃ (Λ : Type) (_ : Fintype Λ) (τ : BaseToll Λ) (I : Type) (U : UFrame I), U.CI ∧
      ∃ (x : I → C) (r : Negative S x Λ), Cloud U r τ ∧ Ride b U r τ
  pad {Λ I : Type} (U : UFrame I) {x : I → C} {r : Negative S x Λ} {τ : BaseToll Λ} :
    Cloud U r τ →
    ∀ {J : Type} (V : UFrame J) (f : J → I) (Y : J → N), Tendsto f V.f U.f →
      (∀ j, len C (x (f j)) * len N (Y j) = 1) →
      IsCloud V (r.pad f Y) τ

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
