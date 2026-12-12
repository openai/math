module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.FamGeometry

/-! Existence of fortified curves. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Curve

class Fortification : Prop where
  fortify {F : Farm} {G : TameFamily F} (B : G.Curve) (p : Nat.Primes)
    {x : G.good} {n : ℕ} (γ : Fin n → Curves.πpath x x)
    (h : Captures B.slice.g γ) :
    ∃ B' : G.Curve, B'.Fortified p ∧ Captures B'.slice.g γ

end OAI.NumberTheory.Transcendence.MumfordTate.M.TameFamily.Curve
