module

public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Convex.Continuous

/-!
# Area identity for joint profits

The max of `u-s*r` and of `d-s*u`, as functions of `s`, when they have common
maximizers, are related by an area identity. We use this in the support
lemma, to deduce heredity of optimizers when cutting the lattice.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

/-- Profit curves with common optimizers. -/
def Couple (p q : ℝ → ℝ) : Prop :=
  ∀ s, ∃ r u d : ℝ,
    p s = u - s * r ∧ q s = d - s * u ∧
    (∀ t, u - t * r ≤ p t) ∧ (∀ t, d - t * u ≤ q t)

namespace Couple

variable {p q p' q' : ℝ → ℝ}

lemma add (h : Couple p q) (h' : Couple p' q') :
    Couple (fun s => p s + p' s) (fun s => q s + q' s) := by
  intro s
  obtain ⟨r, u, d, h₁, h₂, h₃, h₄⟩ := h s
  obtain ⟨r', u', d', h₁', h₂', h₃', h₄'⟩ := h' s
  exact ⟨r + r', u + u', d + d',
    by dsimp only; rw [h₁, h₁']; ring, by dsimp only; rw [h₂, h₂']; ring,
    fun t => by linarith only [h₃ t, h₃' t],
    fun t => by linarith only [h₄ t, h₄' t]⟩

end Couple
end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
end

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Couple

open MeasureTheory Filter

private lemma lip (p : ℝ → ℝ)
    (h : ∀ s, ∃ r u : ℝ, p s = u - s * r ∧ ∀ t, u - t * r ≤ p t) :
    LocallyLipschitz p := by
  apply ConvexOn.locallyLipschitz
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb he
  simp only [smul_eq_mul]
  obtain ⟨r, u, e, k⟩ := h (a * x + b * y)
  rw [e]
  calc
    _ = (a+b)*u - (a*x+b*y)*r := by rw [he, one_mul]
    _ = a*(u-x*r) + b*(u-y*r) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (k x) ha)
      (mul_le_mul_of_nonneg_left (k y) hb)

variable {p q p' q' : ℝ → ℝ}

private lemma ac (h : LocallyLipschitz p) : AbsolutelyContinuousOnInterval p 0 1 :=
  (h.locallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_uIcc)
    |>.choose_spec.absolutelyContinuousOnInterval

private lemma deriv (u r s : ℝ) (hp : DifferentiableAt ℝ p s)
    (e : p s = u - s * r) (k : ∀ t, u - t * r ≤ p t) :
    HasDerivAt p (-r) s := by
  have h : IsLocalMin (fun t => p t + t * r) s :=
    Eventually.of_forall fun t => by change p s + s * r ≤ p t + t * r; linarith only [e, k t]
  have hd := h.hasDerivAt_eq_zero (hp.hasDerivAt.add ((hasDerivAt_id' s).mul_const r))
  have : _root_.deriv p s = -r := by linarith only [hd]
  exact this ▸ hp.hasDerivAt

private lemma area (h : Couple p q) :
    Continuous p ∧ (∫ s in (0:ℝ)..1, 2 * p s) = p 1 - q 1 + q 0 := by
  have hp := lip p fun s => by obtain ⟨r, u, _, e, _, k, _⟩ := h s; exact ⟨r, u, e, k⟩
  have hq := lip q fun s => by obtain ⟨_, u, d, _, e, _, k⟩ := h s; exact ⟨u, d, e, k⟩
  refine ⟨hp.continuous, ?_⟩
  have hid : AbsolutelyContinuousOnInterval (fun s : ℝ => s) 0 1 :=
    LipschitzWith.id.lipschitzOnWith.absolutelyContinuousOnInterval
  have hac : AbsolutelyContinuousOnInterval (fun s => s * p s - q s) 0 1 :=
    (hid.fun_mul (ac hp)).sub (ac hq)
  convert hac.integral_deriv_eq_sub using 1
  · refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(ac hp).ae_differentiableAt, (ac hq).ae_differentiableAt] with s hs ks hs'
    have hs'' := Set.uIoc_subset_uIcc hs'
    obtain ⟨r, u, d, e, e', k, k'⟩ := h s
    have hd := ((hasDerivAt_id' s).mul (deriv u r s (hs hs'') e k)).sub
      (deriv d u s (ks hs'') e' k')
    exact (by rw [e]; ring : 2 * p s = 1 * p s + s * -r - -u).trans hd.deriv.symm
  · simp only [one_mul, zero_mul, zero_sub, sub_neg_eq_add]

/-- Equality forced by the area identity. -/
public lemma rigidity (h : Couple p q) (h' : Couple p' q') (hle : ∀ s, p s ≤ p' s)
    (hp : p 1 = p' 1) (hq₀ : q 0 = q' 0) (hq₁ : q 1 = q' 1)
    {s : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1) : p s = p' s := by
  by_contra hne
  obtain ⟨c, a⟩ := h.area
  obtain ⟨c', a'⟩ := h'.area
  have hlt : (∫ t in (0:ℝ)..1, 2 * p t) < (∫ t in (0:ℝ)..1, 2 * p' t) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt zero_lt_one
      (continuous_const.mul c).continuousOn (continuous_const.mul c').continuousOn
      (fun t _ => mul_le_mul_of_nonneg_left (hle t) zero_le_two)
      ⟨s, ⟨hs, hs'⟩, mul_lt_mul_of_pos_left ((hle s).lt_of_ne hne) zero_lt_two⟩
  rw [a, a', hp, hq₀, hq₁] at hlt
  exact lt_irrefl _ hlt

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Couple
