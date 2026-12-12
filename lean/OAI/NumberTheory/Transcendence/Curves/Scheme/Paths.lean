module

public import OAI.NumberTheory.Transcendence.Curves.Basic
public import OAI.NumberTheory.Transcendence.Curves.AlgebraDefs
public import OAI.NumberTheory.Transcendence.Geo.An.SolAff
public import OAI.NumberTheory.Transcendence.Geo.Point.RatPt
public import OAI.NumberTheory.Transcendence.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.Topology.Connected.PathConnected

/-! # Generating paths by curves -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry SFT Topology

namespace OAI.NumberTheory.Transcendence.Curves

variable {k : Type} [Field k] (ι : k →+* ℂ)
variable {X : SchFT k} {x y : X.ratPt}

/-- Realization of a path class by a smooth affine curve: some path in
the class lifts to the curve, between distinct marked points. -/
def ViaCurve (γ : πpath (X.ratMap (Sp.pt ι) x) (X.ratMap (Sp.pt ι) y)) : Prop :=
  ∃ (A : Type) (_ : CommRing A) (_ : Algebra k A) (_ : SmoothCurve k A)
    (f : aff k A ⟶ X) (a b : Sol (.id k) A)
    (δ : Path (a.map ι : Sol ι A) (b.map ι)) (p : Path _ _),
    PathConnectedSpace (Sol ι A) ∧ a ≠ b ∧ f.pt a.affPt = x ∧ f.pt b.affPt = y ∧
    (Path.Homotopic.Quotient.mk p = γ) ∧ (∀ t, f.pt (δ t).affPt = p t)

local notation "iQ" => algebraMap qbar ℂ
local notation "q" => Sp.pt iQ

/-- Path generation by curves: locally (single curve) and globally (composites). -/
class CurvePathGeneration : Prop where
  local_viaCurve (X : SchFT qbar) [Smooth X.π] (z : X.pt q) :
    ∃ U ∈ 𝓝 z, ∀ x y : X.ratPt, ∀ p : Path (X.ratMap q x) (X.ratMap q y),
      Set.range p ⊆ U → ViaCurve iQ (.mk p)
  induction (X : SchFT qbar) [Smooth X.π]
    (P : ∀ x y : X.ratPt, πpath (X.ratMap q x) (X.ratMap q y) → Prop)
    (curve : ∀ x y γ, ViaCurve iQ γ → P x y γ)
    (trans : ∀ x y z γ δ, P x y γ → P y z δ → P x z (γ.trans δ)) :
    ∀ x y γ, P x y γ

end OAI.NumberTheory.Transcendence.Curves
