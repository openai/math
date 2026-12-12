module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.Rational
public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FProfiles
public import OAI.NumberTheory.Transcendence.Groups.RSys.ISum
public import Mathlib.NumberTheory.NumberField.Basic

/-!
# Comparison on pure panoramas (interface)
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec
open Groups Curves View

variable {r : ℕ} {c : Chart r} {S : c.Scene} {n : Type} [DecidableEq n] [Fintype n]

def SceneTest (T : S.view.Pan n) : Prop :=
  ∀ {x : c.U} (γ : πpath c.a x)
    {K : Type} [Field K] [NumberField K] (s : K →+* ℂ) (φ : c.R →+* K)
    (h : s.comp φ = c.ev x),
      Compared (specialize T γ (S.dec γ s φ h))

abbrev focus (T : S.view.Pan n) (s : FracPol r →+* ℂ) (γ : πpath c.a (c.gener s)) :=
  specialize T γ (S.dec γ s c.gen (c.ev_gener s).symm)

/-- Each finite sum of pure systems passing the number-field test has
bounds at every focus (generic embedding), with equality for very general. -/
def Panorama : Prop :=
  ∀ {r : ℕ} {c : Chart r} (S : c.Scene), S.GoodGroup →
    ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (d : ι → FI)
      (T : ∀ i, S.view.Pan (d i)), (∀ i, ∃ w, Pure (T i) w) →
      SceneTest (RSys.iSum T) →
        ∃ p, Most p ∧ ∀ s γ, Bounds (focus (RSys.iSum T) s γ) (p (point s))

end OAI.NumberTheory.Transcendence.MumfordTate.Spec
