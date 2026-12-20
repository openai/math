module

public import OAI.NumberTheory.ShaAV.MX.Eval.Slope
public import OAI.NumberTheory.ShaAV.MX.Eval.CostAux

/-!
# Final cost bounds for evaluation matrices

These lemmas are used with a right inverse as the matrix of column
coefficients. Its cost is the `a` in the bounds. The important uniformity
is as follows:

* For the static evaluation (no probe variables), the cost beyond `a`
  is linear in the degree. Its coefficient is bounded in terms of the
  level and canonical height downstairs. The implied constant depends
  only on the geometry.
* For paths on coordinate axes (center zero), we get series costs with
  a fixed slope, independent of both degree and axis, with global bound
  linear in level. Again the implied constant depends only on geometry.
* For general admissible paths, the bound is non-uniform in center, path
  and level. We will only need the growth in degree and probe order once
  these are fixed.

In all these statements, we only require avoiding the pole downstairs
and taking the degree large enough (relative to the level and `m`).
-/

public section
noncomputable section

namespace SAV.MX

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.ShaFiniteness.Jets.Raw

variable [NNData] [MetricKit]
variable {X : AV} [X.Standard] [X.Algebraic]
variable {K : Amb} [NumberField K] {b : X.ι → ℂ} {l : ℕ} {x : X} {t : X.Arc Unit}
variable {ι : Type} {g : ι → X}
variable {κ : Type} {m n N j : ℕ} {A : Matrix (Atom X l m n) κ ℂ} {a : ℝ}

lemma Pole.costs (h : Pole X K b)
    {s : Slack} (hs : baseSlack X ≤ s) (ht : AtomBound X s t)
    (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hx : X.Rat alg x) (hb : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (hm : 4 ^ l * m ≤ m+n) (hN : N ≤ X.e * (m+n))
    (hA : Cost A a) :
    BothCosts (pathEval X b l (m+n) N g x t (columns X A)) (m+n) a
      (rateConst X s X.e * (l + 1 + 4 ^ l * X.height x)) (evalSlope X b l s x) := by
  obtain ⟨_, fr, nr, ar, hr⟩ := hA
  obtain ⟨fs, as'⟩ := h.slope_asum hx hb s
  exact bothCosts_of_bound (by positivity) fr nr ar fs (h.slope_nonneg hb s) as'
    (fun w => h.slope_bound hs ht hg hb hm hN w (hr w))

variable [EvalKit] [NeZero X.g]

lemma Pole.cost_static (h : Pole X K b)
    (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hx : X.Rat K x) (hb : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (hm : 4 ^ l * m ≤ m+n) (hN : N ≤ X.e * (m+n))
    (hA : Cost A a) :
    Cost (staticEval X b l (m+n) N g x (columns X A))
      (a + (m+n) * (evalConst X * (l + 1 + 4 ^ l * X.height x))) := by
  have hp := growthProps X
  have he :
      (pathEval X b l (m+n) N g x (0 : X.Arc Unit) (columns X A)).map
        PowerSeries.constantCoeff =
      staticEval X b l (m+n) N g x (columns X A) :=
    Matrix.ext fun i c => constantCoeff_pathEval X b l (m+n) N g x 0 _ i c rfl
  rw [← he]
  exact (h.costs hp.le (hp.atom (.inl rfl)) hg hx.alg hb hm hN hA).1

lemma Pole.cost_axis (h : Pole X K b)
    (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hm : 4 ^ l * m ≤ m+n) (hN : N ≤ X.e * (m+n))
    (hA : Cost A a) (hj : 0 < j) (i : Fin X.g) :
    SlopedCost j (axisSlope X b l)
      (pathEval X b l (m+n) N g 0 (X.param.axis i) (columns X A))
      ((a + (m+n) * (evalConst X * (l+1))) / j + evalConst X * (l+1)) := by
  have hp := growthProps X
  simpa only [axisSlope, evalConst, X.height_zero, mul_zero, add_zero] using
    (h.costs hp.le (hp.atom (.inr ⟨i,rfl⟩)) hg X.defined_alg.rat_zero
      (by simp [h.zero]) hm hN hA).2 j hj

lemma Pole.cost_path (h : Pole X K b)
    (hg : ∀ i, (2 ^ l : ℕ) • g i = 0)
    (hx : X.Rat K x) (hb : b ⬝ᵥ X.coord ((2 ^ l : ℕ) • x) ≠ 0)
    (ht : t.base = 0) (ht' : t.Adm K) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {κ : Type} {m n N j : ℕ} {A : Matrix (Atom X l m n) κ ℂ} {a : ℝ},
        4 ^ l * m ≤ m+n → N ≤ X.e * (m+n) → Cost A a → 0 < j →
        SeriesCost j (pathEval X b l (m+n) N g x t (columns X A)) ((a + (m+n)*C)/j + C) := by
  have hp := growthProps X
  obtain ⟨s, hs, ha⟩ := hp.adm ht ht'
  refine ⟨rateConst X s X.e * (l + 1 + 4 ^ l * X.height x), ?_, ?_⟩
  · have := X.height_nonneg hx.alg
    exact mul_nonneg (rateConst_nonneg ..) (by positivity)
  · intro _ _ _ _ _ _ _ hm hN hA hj
    exact ((h.costs (hp.le.trans hs) ha hg hx.alg hb hm hN hA).2 _ hj).series

end SAV.MX
