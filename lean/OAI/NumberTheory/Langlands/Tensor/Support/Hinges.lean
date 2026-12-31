module

public import OAI.NumberTheory.Langlands.Tensor.Support.ResultsDefs

/-! Piecewise linear approximation by adding capped ramps. -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor.Support

open Finset MeasureTheory Filter
open scoped Classical Topology

inductive PL : (ℝ → ℝ) → Prop
| shape (s : Shape) : PL s.eval
| add {f g} : PL f → PL g → PL (fun x => f x + g x)
| scale {f} (c : ℝ) : PL f → PL (fun x => c * f x)

private lemma PL.const (c : ℝ) : PL (fun _ => c) := by
  simpa [Shape.eval] using PL.scale c (.shape .total)

private lemma PL.ramp (a b : ℝ) :
    PL (fun x => max 0 (x - a) - max 0 (x - b)) := by
  simpa [Shape.eval, sub_eq_add_neg] using
    PL.add (.shape (.hinge a)) (.scale (-1) (.shape (.hinge b)))

lemma pl_approx (f : ℝ → ℝ) (hf : Continuous f) (a b : ℝ) (hab : a ≤ b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g, PL g ∧ ∀ x ∈ Set.Icc a b, |g x - f x| ≤ ε := by
  have u : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨d, d0, hd⟩ := Metric.uniformContinuousOn_iff.mp u (ε / 2) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt ((b - a) / (d / 2))
  let Done (z : ℝ) := ∃ g, PL g ∧ (∀ x ∈ Set.Icc a z, |g x - f x| ≤ ε) ∧
    ∀ x, z ≤ x → g x = f z
  have base : Done a := by
    refine ⟨_, PL.const (f a), ?_, by simp⟩
    intro x hx
    have : x = a := le_antisymm hx.2 hx.1
    simpa [this] using hε.le
  suffices ∀ n : ℕ, ∀ z : ℝ, a ≤ z → z ≤ b → z - a ≤ n * (d / 2) → Done z by
    obtain ⟨g, q, h, -⟩ := this N b hab le_rfl
      ((div_lt_iff₀ (half_pos d0)).mp hN).le
    exact ⟨g, q, h⟩
  intro n
  induction n with
  | zero =>
    intro z hz _ hz'
    simp only [Nat.cast_zero, zero_mul] at hz'
    exact (show a = z by linarith) ▸ base
  | succ n ih =>
    intro z az zb h
    rcases az.eq_or_lt with e | lt
    · rwa [← e]
    let c := max a (z - d / 2)
    have ac : a ≤ c := le_max_left ..
    have cz : c < z := max_lt lt (by linarith)
    have short : z - c < d := by
      have : z - d / 2 ≤ c := le_max_right ..
      linarith
    have nshort : c - a ≤ n * (d / 2) := by
      rw [Nat.cast_succ] at h
      rw [sub_le_iff_le_add]
      exact max_le (le_add_of_nonneg_left (by positivity)) (by linarith)
    obtain ⟨g, q, h, tail⟩ := ih c ac (cz.le.trans zb) nshort
    let s := (f z - f c) / (z - c)
    have eq : s * (z - c) = f z - f c := div_mul_cancel₀ _ (by linarith)
    refine ⟨_, q.add (.scale s (.ramp c z)), ?_, ?_⟩
    · rintro x ⟨ax, xz⟩
      rw [max_eq_left (sub_nonpos.mpr xz), sub_zero]
      rcases le_total x c with xc | cx
      · rw [max_eq_left (sub_nonpos.mpr xc), mul_zero, add_zero]
        exact h x ⟨ax, xc⟩
      rw [tail x cx, max_eq_right (sub_nonneg.mpr cx)]
      have small (y) (cy : c ≤ y) (yz : y ≤ z) : |f y - f c| < ε / 2 := by
        apply hd _ ⟨ac.trans cy, yz.trans zb⟩ _ ⟨ac, cz.le.trans zb⟩
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr cy)]; linarith
      have step : |s * (x - c)| < ε / 2 := by
        apply lt_of_le_of_lt _ (small z cz.le le_rfl)
        rw [← eq, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr cx),
          abs_of_pos (sub_pos.mpr cz)]
        gcongr
      apply abs_le.mpr
      have := abs_lt.mp (small x cx xz)
      have := abs_lt.mp step
      constructor <;> linarith
    · intro x zx
      have cx := cz.le.trans zx
      rw [tail x cx, max_eq_right (sub_nonneg.mpr cx), max_eq_right (sub_nonneg.mpr zx),
        show x - c - (x - z) = z - c by ring, eq]
      ring

end OAI.NumberTheory.Langlands.Tensor.Support
