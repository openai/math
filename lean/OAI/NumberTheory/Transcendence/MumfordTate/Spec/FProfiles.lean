module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Actual
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FModel

/-! # Specialization profiles (interface)

Build the geometric source of varying systems for P1 §G.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open AlgebraicGeometry Curves

namespace Chart

variable {r : ℕ} (c : Chart r)

/-- A panorama base and specialization maps. -/
structure Scene where
  view : View c.f c.a
  dec {x : c.U} (p : πpath c.a x)
      {K : Type} [Field K] (s : K →+* ℂ) (φ : c.R →+* K)
      (h : s.comp φ = c.ev x) :
    GalAt s →* view.Γ

variable {c} (S : Scene c)

namespace Scene

/-- A varying system models this family and degree: a pure variation,
recovering actual cohomological lenses at every specialization. -/
structure Models (X : SchFT c.R) (i : ℤ)
    {n : Type} [DecidableEq n] [Fintype n] (T : S.view.Pan n) : Prop where
  pure : View.Pure T i
  fiber {x : c.U} (p : πpath c.a x) {K : Type} [Field K]
      (s : K →+* ℂ) (φ : c.R →+* K) (h : s.comp φ = c.ev x)
      {Y : SchFT K} (f : SFT.Cart (Sp.map φ) Y X) :
    ∃ a : (Cell.single Y).Frames s i n,
      a.lens = View.specialize T p (S.dec p s φ h)

/-- Conditions at the group level. -/
structure GoodGroup : Prop where
  trans (p q : πpath c.a c.a) :
    S.view.loop (p.trans q) = S.view.loop q * S.view.loop p
  generate (g : S.view.Γ) :
    ∃ σ : GalAt (algebraMap ℚ ℂ),
      (S.dec (.refl _) (algebraMap ℚ ℂ) c.rat c.ev_a.symm σ)⁻¹ * g ∈
        closure (Set.range S.view.loop)
  dense (s : FracPol r →+* ℂ) (p : πpath c.a (c.gener s)) :
    DenseRange (S.dec p s c.gen (c.ev_gener s).symm)

/-- Conditions for all families. -/
structure Good : Prop extends S.GoodGroup where
  family {X : SchFT c.R} (hX : UniformFamily X) (i : ℤ) :
    ∃ (n : Type) (_ : DecidableEq n) (_ : Fintype n)
      (T : S.view.Pan n), S.Models X i T

end Scene

end Chart

class Profiles : Prop where
  scene {r : ℕ} (c : Chart r) : ∃ S : c.Scene, S.Good

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
