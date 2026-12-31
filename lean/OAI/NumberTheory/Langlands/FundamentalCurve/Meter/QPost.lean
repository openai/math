module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-! # Changing meters for a single reading -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

open Forms

variable {k L L' : Type} [Field k] [Ring L] [Algebra k L] [Ring L'] [Algebra k L']
  {B : CommAlgCat.{0} k} {m : Meter k L} {m' : Meter k L'}
  [m.Regular] [m.Carries m.height] [m'.Regular] [m'.Carries m'.height]
  [Points k] [Points.HeightAPI k]

/-- Postcompose a rational action; if the height scales up to bounded error
on rational operators, the quadratic form scales exactly. -/
public theorem q_post {ρ : B →ₐ[k] L} (f : L →ₐ[k] L')
    (hρ : m.Rational ρ) (hρ' : m'.Rational (f.comp ρ)) {c : ℝ} (hc : 0 ≤ c) (d : ℝ)
    (h : ∀ x, m.rat x → |m'.height (f x) - c * m.height x| ≤ d)
    (p : Phi B) :
    m'.q (f.comp ρ) p = c * m.q ρ p := by
  refine Reading.Scales.q hρ'.ok hρ.ok (Reading.scales_fixed hρ' hρ hc d ?_) p
  intro x y _ hy
  rw [AlgHom.comp_apply,AlgHom.comp_apply]
  obtain ⟨u,hu⟩ := hy
  rw [← hu]
  have hr : m.rat (u : L) := hu.symm ▸ hρ y
  change |m'.height (_ * Ring.inverse ((Units.map f.toMonoidHom u : L'ˣ) : L')) - _| ≤ d
  rw [Ring.inverse_unit, Ring.inverse_unit]
  have hy := h _ (Regular.rat_mul (hρ x) (Regular.rat_inv u hr))
  rw [map_mul] at hy
  exact hy

public theorem q_post_eq {ρ : B →ₐ[k] L} (f : L →ₐ[k] L')
    (hρ : m.Rational ρ) (hρ' : m'.Rational (f.comp ρ))
    (h : ∀ x, m.rat x → m'.height (f x) = m.height x) :
    m'.q (f.comp ρ) = m.q ρ := by
  ext p
  rw [q_post f hρ hρ' zero_le_one 0 (fun x hx => by simp [h x hx]), one_mul]

end OAI.NumberTheory.Langlands.FundamentalCurve.Meter
