module

public import OAI.MeasureTheory.Langlands.AddsTo
public import Mathlib.Analysis.Convex.Integral

/-!
# Half-depth test: bend of a concave chord

At a point of depth `p`, let `x y` be occupations and `r` the
joint occupation on independent tensor factors. Test also the
joint occupations with scalar prefixes of lengths `p/2` and `t`
(on the first predicate). We give closed inequalities from a
representation by independent depth displacements.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric

open _root_.MeasureTheory

structure Crook (p x y r b t z : ℝ) : Prop where
  lower : x*y ≤ p*r
  upper : p*r - x*y ≤ p*(2*b - x)
  mark : r ≤ z + |y-t|

namespace Crook

open MeasureTheory.Langlands

open Filter Topology in
theorem limit {p t x₀ y₀ r₀ b₀ z₀ : ℝ}
    {x y r b z : ℕ → ℝ}
    (h : ∀ n, Crook p (x n) (y n) (r n) (b n) t (z n))
    (hx : Tendsto x atTop (𝓝 x₀)) (hy : Tendsto y atTop (𝓝 y₀))
    (hr : Tendsto r atTop (𝓝 r₀)) (hb : Tendsto b atTop (𝓝 b₀))
    (hz : Tendsto z atTop (𝓝 z₀)) :
    Crook p x₀ y₀ r₀ b₀ t z₀ where
  lower := le_of_tendsto_of_tendsto' (hx.mul hy) (hr.const_mul p) (fun n => (h n).lower)
  upper := le_of_tendsto_of_tendsto' ((hr.const_mul p).sub (hx.mul hy))
    (((hb.const_mul 2).sub hx).const_mul p) (fun n => (h n).upper)
  mark := le_of_tendsto_of_tendsto' hr (hz.add (hy.sub_const t).abs) (fun n => (h n).mark)

variable {F : ℝ → ℝ} {p x y : ℝ}

private theorem chord (h : ConcaveOn ℝ Set.univ F) (h0 : F 0 = 0)
    (hx : F p = x) (hy : y ∈ Set.Icc 0 p) :
    x*y ≤ p*F y := by
  rcases (hy.1.trans hy.2).eq_or_lt with e|e
  · rw [show y = 0 from hy.2.trans_eq e.symm |>.antisymm hy.1,← e]
    simp
  have t := h.2 (Set.mem_univ p) (Set.mem_univ 0) (div_nonneg hy.1 e.le)
    (sub_nonneg.mpr ((div_le_one e).mpr hy.2)) (by ring)
  simp only [smul_eq_mul, hx,h0,mul_zero,add_zero,div_mul_cancel₀ _ e.ne'] at t
  rw [mul_comm x, mul_comm p, ← div_le_iff₀ e, mul_div_right_comm]
  exact t

theorem of_curve (h : ConcaveOn ℝ Set.univ F) (hc : Continuous F) (h0 : F 0 = 0)
    (hx : F p = x) (hy : y ∈ Set.Icc 0 p) {t r : ℝ} (hz : F y ≤ F t + |y-t|)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hs : ∀ᵐ u ∂μ, u ∈ Set.Icc 0 p)
    (hm : AddsTo μ id y) (hr : AddsTo μ F r) :
    Crook p x y r (F (p/2)) t (F t) := by
  have j : r ≤ F y := by
    rw [← hr.eq,← hm.eq]
    exact h.le_map_integral hc.continuousOn isClosed_univ
      (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hm.integrable hr.integrable
  refine ⟨(hm.const_mul x).mono_ae (hr.const_mul p)
    (hs.mono fun _ => chord h h0 hx), ?_, j.trans hz⟩
  have k := h.2 (Set.mem_univ y) (Set.mem_univ (p-y))
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,show 1/2*y+1/2*(p-y) = p/2 by ring] at k
  have u : r + F (p-y) ≤ 2 * F (p/2) := by linarith only [j,k]
  have l : x*(p-y) ≤ p*F (p-y) :=
    chord h h0 hx ⟨sub_nonneg.mpr hy.2,sub_le_self _ hy.1⟩
  linarith only [mul_le_mul_of_nonneg_left u (hy.1.trans hy.2),l]

end Crook
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric
