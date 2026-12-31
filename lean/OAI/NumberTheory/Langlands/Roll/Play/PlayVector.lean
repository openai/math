module

public import OAI.NumberTheory.Langlands.Roll.Play
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Vector form of the play lemma. -/

public section

open MeasureTheory
open scoped RealInnerProductSpace
namespace OAI.NumberTheory.Langlands.Roll

open Analysis.Langlands MeasureTheory.Langlands
open GaloisReciprocity.Probe

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    [MeasurableSpace K] [BorelSpace K]
    {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma Play.vector {S : Roll K} {D : Param K → EulerData ℚ}
    (hs : S.Play D) {q : LieQuotient K} {p : Pulse} (hp : p.Basic)
    {F : q.G → E} (hf : ∀ x, Age.Tuned (fun y => ⟪x, F y⟫))
    {H : K → ℝ} (hH : ∀ k,
      (∫ x, ⟪F (q.proj x), F (q.proj (x * k⁻¹))⟫ ∂haarProb K) = H k)
    (hz : (∫ k, H k ∂haarProb K) = 0)
    (b : OrthonormalBasis ι ℝ E) :
    ∃ f : ι → Age q.G,
      (∀ i z, f i z = ⟪b i, p.a z.1.toAdd • F z.2⟫) ∧
      (∀ i, Age.H (f i) = 0) ∧ (∀ i, Age.V (f i) = 0) ∧
      Spectrum D (fun k => ∫ u, H (u*k*u⁻¹) ∂haarProb K) p.corr
        (∑ i, (S.score q).Q (f i)) := by
  simp only [real_inner_smul_right]
  refine hs q p hp _ (fun i => hf (b i)) H (fun k => ?_) hz

  rw [← hH, ← (haarProb_preserving q.proj q.proj_surjective).map_eq, integral_map]
  · congr 1
    funext x
    rw [map_mul, map_inv, ← b.sum_inner_mul_inner]
    simp only [real_inner_comm (b _) (F (q.proj x))]
  · exact q.proj.continuous.aemeasurable
  · exact (continuous_finsetSum _ fun i _ =>
      ((hf (b i)).continuous.mul ((hf (b i)).continuous.comp
        (continuous_id.mul continuous_const)))).aestronglyMeasurable

end OAI.NumberTheory.Langlands.Roll
