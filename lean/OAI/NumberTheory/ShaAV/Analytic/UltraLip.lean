module

public import OAI.NumberTheory.ShaAV.Analytic.Convergence

/-!
# Closed-polydisc Lipschitz bound from a coefficient bound

At a finite world, if the appropriately scaled coefficients are bounded by `B`,
the values on the closed polydisc (wherever given by convergent sums) are also
bounded by `B`, and differences by `B` times the normalized distance.

This formulation works even for boundary points: neither the radius nor the
coefficient bound needs slack.
-/

@[expose] public section
namespace OAI.NumberTheory.RankCircuits.EC.World
open MvPowerSeries Filter

variable {w : World} [Mist.Ultra w.v] {ι : Type*} {r : ι → ℝ} {x y : ι → ℂ}

/-- Monomial difference bound, in normalized coordinates. -/
lemma ultra_monomial_lip (hx : x ∈ w.cdisc r) (hy : y ∈ w.cdisc r)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ r i * d) (α : ι →₀ ℕ) :
    w.v (monomialValue α x - monomialValue α y) ≤ monomialValue α r * d := by
  let P (a b : ℂ) (s : ℝ) := w.v a ≤ s ∧ w.v b ≤ s ∧ w.v (a - b) ≤ s * d
  have one : P 1 1 1 := by simp [P, hd]
  have mul {a b c e s t} (h₁ : P a b s) (h₂ : P c e t) : P (a * c) (b * e) (s * t) := by
    unfold P at h₁ h₂ ⊢
    rw [show a * c - b * e = a * (c - e) + (a - b) * e by ring]
    mist only [h₁, h₂, hd]
  have pow i n : P (x i ^ n) (y i ^ n) (r i ^ n) := by
    induction n with
    | zero => simpa using one
    | succ _ ih =>
      rw [pow_succ, pow_succ, pow_succ]
      exact mul ih ⟨hx i, hy i, h i⟩
  have prod (s : Finset ι) : P (∏ i ∈ s, x i ^ α i) (∏ i ∈ s, y i ^ α i)
      (∏ i ∈ s, r i ^ α i) := by
    classical
    induction s using Finset.induction_on with
    | empty => simpa using one
    | insert _ _ hi ih =>
      simp only [Finset.prod_insert hi]
      exact mul (pow _ _) ih
  exact (prod α.support).2.2

variable {F : MvPowerSeries ι ℂ} {B : ℝ} {a b : ℂ}

/-- A coefficient bound controls series values even on the boundary,
wherever the series sums. -/
lemma CoeffBound.ultra_value (hc : w.CoeffBound r F B)
    (hx : x ∈ w.cdisc r) (ha : w.Sums F x a) :
    w.v a ≤ B := by
  refine le_of_tendsto' (sums_iff.mp ha).limit.norm (fun s => ?_)
  simpa only [w.loss_ultra, one_mul] using
    w.v_sum s _ hc.nonneg (fun α _ => hc.term_le hx α)

/-- Lipschitz bound on the closed polydisc (wherever both sums exist). -/
lemma CoeffBound.ultra_lip (hc : w.CoeffBound r F B)
    (hx : x ∈ w.cdisc r) (hy : y ∈ w.cdisc r)
    (ha : w.Sums F x a) (hb : w.Sums F y b)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ i, w.v (x i - y i) ≤ r i * d) :
    w.v (a - b) ≤ B * d := by
  refine le_of_tendsto' ((sums_iff.mp ha).limit.sub (sums_iff.mp hb).limit).norm (fun s => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (w.v_sum s _ (mul_nonneg hc.nonneg hd) ?_).trans (by rw [w.loss_ultra, one_mul])
  intro α _
  rw [← mul_sub]
  mist only [hc α, ultra_monomial_lip hx hy hd h α, hd]

end OAI.NumberTheory.RankCircuits.EC.World
