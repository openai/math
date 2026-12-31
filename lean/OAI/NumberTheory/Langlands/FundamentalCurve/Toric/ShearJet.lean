module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.ShearMat
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Axes

/-!
# Jet input to the shear proof
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric


open OC
open ArithmeticIntersections.Toric (DyadRoot)
open scoped Ac

variable {s : Scale} {B : Base} (r : Realization s B)

def shear (A w D : ℝ) (p q : ℕ) :
    Mor ((shelf r A).gen ⊗ₒ (shelf r w).gen) ((shelf r w).gen ⊗ₒ (shelf r D).gen) :=
  r.map (F := ⊥) (pair s A w) (pair s w D) (shearM s A w D p q)

def ShearJet :=
  ∀ (A w D : ℝ) (m p q : ℕ), 0 < m → 0 < w → 0 < D → A = D + m*w → p ≤ m → q ≤ m →
    ∀ (a t : DyadRoot) (h d : ℝ), 0 ≤ h → 0 ≤ d →
      (shear r A w D p q).push
        (((axes r A).pkt (.ofDyad a) h).tensor ((axes r w).pkt (.ofDyad t) d)) ≤
          ((axes r w).pkt (.ofDyad ((a^p / a^q) * t)) (h+d)).tensor ⊤

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
