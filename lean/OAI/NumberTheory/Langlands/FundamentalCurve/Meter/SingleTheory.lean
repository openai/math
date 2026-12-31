module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Single
public import OAI.NumberTheory.Langlands.FundamentalCurve.Meter.Joint
import OAI.NumberTheory.Langlands.FundamentalCurve.Reading.HeightTheory

/-!
# Single metered actions

Transport lemmas. A metered homomorphism respecting rationality and scaling
heights up to an additive constant scales stable q exactly.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Meter

open Forms CategoryTheory

variable {k L M : Type} [Field k] [Ring L] [Ring M] [Algebra k L] [Algebra k M]
  {m : Meter k L} {n : Meter k M}
  {R S : CommAlgCat.{0} k} {ρ : R →ₐ[k] L} {σ : S →ₐ[k] L}

lemma Rational.joint [m.Regular]
    (add : ∀ {x y}, m.rat x → m.rat y → m.rat (x+y))
    (hr : m.Rational ρ) (hs : m.Rational σ)
    (hc : ∀ x y, Commute (ρ x) (σ y)) :
    m.Rational (joint ρ σ hc) := by
  intro z
  induction z using TensorProduct.inductionOn with
  | add _ _ ha hb => rw [map_add]; exact add ha hb
  | tmul x y =>
    rw [Meter.joint, Algebra.TensorProduct.lift_tmul]
    exact Regular.rat_mul (hr x) (hs y)

variable [Points k] [Points.HeightAPI k]
  [m.Regular] [m.Carries m.height] [n.Regular] [n.Carries n.height]

namespace Rational

lemma q_comp (hr : m.Rational ρ) (f : S ⟶ R) (p : Phi S) :
    m.q (ρ.comp f.hom) p = m.q ρ (Phi.map f p) :=
  hr.ok.q_hom _ _

lemma bil_comp (hr : m.Rational ρ) (f : S ⟶ R) (p q : Phi S) :
    (m.q (ρ.comp f.hom)).bil p q = (m.q ρ).bil (Phi.map f p) (Phi.map f q) := by
  have e : m.q (ρ.comp f.hom) = (m.q ρ).comp (Phi.map f) := RatPSD.ext (hr.q_comp f)
  rw [e]; rfl

end Rational

/-- Stable comparison hypothesis. Only the partial monoid homomorphism and
coarse scaling on rational elements are needed. -/
structure Through (m : Meter k L) (n : Meter k M) (c : ℝ) (f : L → M) : Prop where
  nonneg : 0 ≤ c
  one : f 1 = 1
  mul {x y} : m.rat x → m.rat y → f (x*y) = f x * f y
  rat {x} : m.rat x → n.rat (f x)
  bound : ∃ d, ∀ x, m.rat x → |n.height (f x) - c * m.height x| ≤ d

namespace Through
variable {c : ℝ} {f : L → M}

omit [Points k] [Points.HeightAPI k] [m.Carries m.height] [n.Regular] [n.Carries n.height] in
lemma inverse (h : m.Through n c f) {x} (hx : m.rat x) (hx' : IsUnit x) :
    f (Ring.inverse x) = Ring.inverse (f x) := by
  obtain ⟨x, rfl⟩ := hx'
  have hx' := Regular.rat_inv x hx
  let u : Mˣ := ⟨f x, f (x⁻¹ : Lˣ), by rw [← h.mul hx hx', Units.mul_inv, h.one],
    by rw [← h.mul hx' hx, Units.inv_mul, h.one]⟩
  rw [Ring.inverse_unit]; exact (Ring.inverse_unit u).symm

variable {τ : R →ₐ[k] M}

lemma q (h : m.Through n c f) (hr : m.Rational ρ) (hf : ∀ x, τ x = f (ρ x))
    (p : Phi R) : n.q τ p = c * m.q ρ p := by
  have ht : n.Rational τ := fun x => by rw [hf]; exact h.rat (hr x)
  apply Reading.Scales.q ht.ok hr.ok
  obtain ⟨d, hd⟩ := h.bound
  apply Reading.scales_fixed ht hr h.nonneg d
  intro x y _ hy
  have hry : m.rat (Ring.inverse (ρ y)) := by
    simpa only [← Ring.inverse_unit, IsUnit.unit_spec] using Regular.rat_inv hy.unit (hr y)
  rw [hf x, hf y, ← h.inverse (hr y) hy, ← h.mul (hr x) hry]
  exact hd _ (Regular.rat_mul (hr x) hry)

lemma bil (h : m.Through n c f) (hr : m.Rational ρ) (hf : ∀ x, τ x = f (ρ x))
    (p q : Phi R) :
    (n.q τ).bil p q = c * (m.q ρ).bil p q := by
  have e := h.q hr hf (p + q)
  rw [RatPSD.add, RatPSD.add, h.q hr hf, h.q hr hf q] at e
  linear_combination e / 2

lemma q_map (h : m.Through n c f) {τ : S →ₐ[k] M}
    (hr : m.Rational ρ) (ht : n.Rational τ)
    (u : R ⟶ S) (hf : ∀ x, τ (u x) = f (ρ x))
    (p : Phi R) : n.q τ (Phi.map u p) = c * m.q ρ p := by
  rw [← ht.q_comp]
  exact h.q hr hf p

end Through
