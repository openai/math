module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Value
public import OAI.NumberTheory.Langlands.Tensor.ModularAPI.ModularAPI
public import OAI.NumberTheory.Langlands.Tensor.CalculusChange
import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic

/-! Spectral comparison with normalization on boundary. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

variable {X Z K : Type} [Field K] {p : Price X K} {w : ℝ}

theorem respects_scale {R : Comparisons K} (hp : p.Respects R) (hw : 0 ≤ w) :
    (p.scale w).Respects R := by
  intro _ _ _ f x y h
  rw [Price.scale_along]
  exact mul_le_mul_of_nonneg_left (hp f h) (WithBot.coe_nonneg.mpr hw)

theorem relabel_ne (f : X → Z) {D : Test X K} (h : D ≠ 0) :
    Test.relabel f D ≠ 0 := mt (Test.relabel_eq_zero ..).mp h

variable [Finite X] [Nonempty X]

private theorem zero_two [SpectrumAPI] (hp : p.Law .trivial)
    (hz : value p 2 = 0) (D) (hd : D ≠ 0) :
    value p D ≤ 0 := by
  obtain ⟨k,hk⟩ := SpectrumAPI.ordinary_rules.bounded D (one_ne_zero)
  rw [mul_one] at hk
  have hi := hp.respects_ordinary.le hk
  rwa [price_eq hp hd,price_eq hp (pow_ne_zero k Test.two_ne),
    value_pow hp Test.two_ne,hz,mul_zero,WithBot.coe_le_coe] at hi

private theorem normalize (hp : p.Law .trivial) (hz : 0 < value p 2) (hw : 0 < w) :
    ∃ r, 0 < r ∧ p.scale r ∈ spectrum X K w := by
  let r := w * Real.log 2 / value p 2
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r,hr,hp.scale_trivial hr,?_⟩
  unfold Price.scale
  rw [price_eq hp Test.two_ne, ← WithBot.coe_mul, div_mul_cancel₀ _ hz.ne']

variable [NumberField K] [Finite Z] [Nonempty Z]

theorem boundary_compare [SpectrumAPI] [ModularAPI]
    (hw : 0 < w) {f : X → Z} {D : Test X K} {Y : Test Z K}
    (hd : D ≠ 0) (hy : Y ≠ 0)
    (h : ∀ q : Price Z K, q.Law .trivial → q.Respects Modular →
      q.along f ∈ spectrum X K w → value (q.along f) D ≤ value q Y) :
    Modular (Test.relabel f D) Y := by
  refine ModularAPI.rules.compare ModularAPI.saturated hw hy ?_
  rintro q ⟨law,-⟩ respects
  have k := law.along f
  rcases (value_nonneg k 2).eq_or_lt with hz|hz
  · rw [price_relabel q,price_eq k hd,price_eq law hy,WithBot.coe_le_coe]
    exact (zero_two k hz.symm _ hd).trans (value_nonneg law _)
  obtain ⟨r,hr,mem⟩ := normalize k hz hw
  rw [← Price.scale_along] at mem
  have k' := law.scale_trivial hr
  have hi : q.scale r (Test.relabel f D) ≤ q.scale r Y := by
    rw [price_relabel (q.scale r),price_eq mem.1 hd,price_eq k' hy,WithBot.coe_le_coe]
    exact h _ k' (respects_scale respects hr.le) mem
  rw [← inv_mul_price hr.ne' (q _),← inv_mul_price hr.ne' (q Y)]
  exact mul_le_mul_of_nonneg_left hi (WithBot.coe_nonneg.mpr (by positivity))

end OAI.NumberTheory.Langlands.Tensor.HeightProof
