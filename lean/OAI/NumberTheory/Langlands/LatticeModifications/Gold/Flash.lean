module

public import OAI.NumberTheory.Langlands.LatticeModifications.Spire

/-! # Price crossing geometry -/

@[expose] public section

noncomputable section
open Set

namespace OAI.NumberTheory.Langlands.LatticeModifications.Gold

open MGL FieldSetup
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

/-- At depth `j`, the images paid on side `d` cover those paid on the other side,
over motions in `B`. Use as input geometry for `Crossbar`.

Here `f,g` are the actual left and right fees evaluated on unary poses.
They remain in **left/right** order when switching the requested direction `d`.
Their sizes `u d` are compared absolutely: the aperture condition is independent
of the bounds on the profiles. -/
def Flash (s : Spire l) (j : ℝ) (f g : s.q.Pair → ℝ) (d : Bool)
    (B : Set (Offset S.n F)) : Prop :=
  ∃ (E : Bool → s.q.Pair → ℝ) (u : Bool → ℝ) (θ : ℝ),
    (∀ b, ∃ c, ∀ x, E b x ∈ Icc 0 c) ∧
    (∀ b, 0 ≤ u b) ∧
    (∀ x, f x = u false * E false x) ∧
    (∀ y, g y = u true * E true y) ∧
    0 < θ ∧
    j ≤ (u (!d) - u d) * θ ∧
    ∀ t, 0 < t → ∀ h ∈ B, ∀ x y : s.q.Pair,
      (if d then y.Link x s.w t h else x.Link y s.w t h) →
      θ * t < E d x → θ * t ≤ E (!d) y

lemma Flash.weaken {s : Spire l} {j j' f g d B B'}
    (p : Flash s j f g d B) (hj : j' ≤ j) (sub : B' ⊆ B) :
    Flash s j' f g d B' := by
  obtain ⟨E,u,θ,hE,hu,hf,hg,hθ,hj',h⟩ := p
  exact ⟨E,u,θ,hE,hu,hf,hg,hθ,hj.trans hj',fun t ht z hz => h t ht z (sub hz)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Gold
