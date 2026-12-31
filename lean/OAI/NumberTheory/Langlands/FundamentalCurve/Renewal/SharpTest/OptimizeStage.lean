module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.Stage
import OAI.NumberTheory.Langlands.Profile.MeanOps
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ED.WidthReal

/-! # Both optimization arguments from a common sharp test -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections Arith ED
open scoped InnerProductSpace NNReal

attribute [local instance] InnerProductSpace.complexToReal

variable [Division]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ} {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
variable {V : HilbRep (TimeGroup G)}
variable {d e : Type} [Fintype d] [Fintype e]
variable {u : (d → ℂ) →ₗ[ℂ] V} {v : (e → ℂ) →ₗ[ℂ] V}
variable {F : Parade P L G d} {A : Diagram e R.B}
variable {ι : Type} [Fintype ι]

namespace SharpTest

private theorem small' (H : SharpTest l m s)
    (h : Stage l m s V u v F A)
    {w} {f : Profile G} (hf : l.RegularLSC f) (hw : f.mass < w)
    (X : ι → d → ℂ) (Y : ι → e → ℂ) :
    0 ≤ l.slotCost f + 2 * (∑ i, ⟪f.mean V (u (X i)), v (Y i)⟫_ℝ) +
      four s.skew (coeffs u (s.vomega (F.domain w) (F.T w)) X) (s.vec A ∘ Y) := by
  have he := H.elastic V u h.parade h.shift (f.mass_nonneg.trans_lt hw)
  have hd (k : Type) : DenseRange (fun x : ι → k → GaussRat =>
      fun i => GaussRat.toComplex ∘ x i) :=
    DenseRange.piMap (fun _ => GaussRat.denseRange_row)
  let g (p : (ι → d → ℂ) × (ι → e → ℂ)) :=
    l.slotCost f + 2 * (∑ i, ⟪f.mean V (u (p.1 i)), v (p.2 i)⟫_ℝ) +
      four s.skew (coeffs u (s.vomega (F.domain w) (F.T w)) p.1) (s.vec A ∘ p.2)
  have hg : Continuous g := by
    apply Continuous.add (continuous_const.add (continuous_const.mul ?_))
    · exact he.continuous_four _
        (fun i => (continuous_apply i).comp continuous_fst)
        (fun i => (s.vec A).continuous_of_finiteDimensional.comp
          ((continuous_apply i).comp continuous_snd))
    · exact continuous_finsetSum _ fun i _ =>
        ((f.mean V).continuous.comp (u.continuous_of_finiteDimensional.comp
          ((continuous_apply i).comp continuous_fst))).inner
            (v.continuous_of_finiteDimensional.comp ((continuous_apply i).comp continuous_snd))
  show 0 ≤ g (X, Y)
  exact ((hd d).prodMap (hd e)).induction_on (X, Y) (isClosed_le continuous_const hg)
    fun p => H.small h hf hw p.1 p.2

/-- Diagonal test. Scale both the profile and the mixed width
to apply the arithmetic inequality regardless of mass. -/
theorem test (H : SharpTest l m s) (h : Stage l m s V u v F A)
    {w} (hw : 0 < w) {f : Profile G} (hf : l.RegularLSC f)
    (X : ι → d → ℂ) (hx : Orthonormal ℝ (u ∘ X))
    (Y : ι → e → ℂ) :
    Test s.skew (coeffs u (s.vomega (F.domain w) (F.T w)) X) (s.vec A ∘ Y)
      (l.slotCost f) (∑ i, ⟪f.mean V (u (X i)), v (Y i)⟫_ℝ) := by
  have he := H.elastic V u h.parade h.shift hw
  refine ⟨he.contractive X hx, ?_⟩
  obtain ⟨c,hc,hf',hw',hl⟩ := H.shrink hf hw
  let r : ℝ := -(c : ℝ) / 4
  let Y' := fun i => (r : ℂ) • Y i
  have e₁ : s.vec A ∘ Y' = r • (s.vec A ∘ Y) := by
    funext i
    simp [Y', ← Complex.coe_smul]
  have e₂ (i) : v (Y' i) = r • v (Y i) := by
    simp [Y', ← Complex.coe_smul]
  have hb := H.small' h hf' hw' X Y'
  rw [hl, e₁, four_smul, Profile.mean_smul] at hb
  simp only [e₂, smul_apply, real_inner_smul_left, real_inner_smul_right,
    ← Finset.mul_sum, r] at hb
  apply nonneg_of_mul_nonneg_right _ (pow_pos hc 2)
  linarith

/-- Bessel when realization of a specific list (and of its images under the
mean in the same configuration) has produced a stage. -/
theorem bessel (H : SharpTest l m s) (h : Stage l m s V u v F A)
    {f : Profile G} (hf : l.RegularLSC f)
    (X : ι → d → ℂ) (Y : ι → e → ℂ)
    (hx : Orthonormal ℝ (u ∘ X))
    (hy : ∀ i, v (Y i) = f.mean V (u (X i)))
    (hv : ∀ y, ‖s.vec A y‖ = ‖v y‖) :
    ∑ i, ‖f.mean V (u (X i))‖ ^ 2 ≤ 4 * l.slotCost f := by
  have ht := H.test h zero_lt_one hf X hx Y
  simp only [hy, real_inner_self_eq_norm_sq] at ht
  apply ht.bessel
  simp [hv, hy]

end SharpTest
end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
