module

public import OAI.NumberTheory.Langlands.LatticeModifications.Gold.Duty

/-! # Offers for joint-denominator interpolation -/

@[expose] public section

noncomputable section
open Set Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open Duty

variable {S A Λ : Type*} [Lattice Λ] [Ranked Λ] [BT Λ]

variable (D : Duty S A Λ) (f g : S → ℝ) (c : A) (a cap : ℝ)

/-- One endpoint offer. -/
def EndOffer (U : Set S) (b : ℝ) : Prop :=
  b ≤ cap ∧ (∀ x ∈ U, b ≤ f x) ∧
  (∀ᶠ F in atBot, Chord (D.box (fun _ => 0) U F c)) ∧
  ∀ t > 0, ∃ d ∈ Icc t (max t cap),
    ∀ x ∈ U ∩ D.fits c d, b + a*(d-t) ≤ g x

/-- Interpolated offer. -/
def Medal (U : Set S) (b : ℝ) : Prop :=
  EndOffer D f g c a cap U b ∨
  ∃ (W : ℝ → Set S) (h H u l : ℝ), h ∈ Icc 0 H ∧
    U = W h ∧ b = u*h+l ∧
    EndOffer D f g c a cap (W 0) l ∧
    EndOffer D f g c a cap (W H) (u*H+l) ∧
    ∀ t > 0, ∀ᶠ F in atBot,
      Chord (fun y ↦ D.box (fun _ => 0) (W y) F c t)

def Offers : Prop :=
  ∀ ε > 0, ∃ J : Finset (Set S × ℝ),
    (∀ z ∈ J, Medal D f g c a cap z.1 z.2) ∧
    ∀ x, ∃ z ∈ J, x ∈ z.1 ∧ f x ≤ z.2 + ε

/-- Root fee f may be substituted for contributions paying g. -/
def Funds [Preorder A] (Ω : A) : Prop :=
  ∃ cap, ∀ c ≤ Ω, Offers D f g c a cap

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
