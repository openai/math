module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ScalarPair
import OAI.NumberTheory.Langlands.PrimeSummable

/-!
# Forming a corona
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory _root_.OAI.NumberTheory.Langlands.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


/-- ζ input. -/
class Primer : Prop where
  scalar (S : Set Nat.Primes) : S.Finite → ∃ μ, ScalarSpectrum S μ

namespace Oxide

variable (s : Oxide L)

def coeff (i : Mode L) (q) := i.coeff (s.Λ q)

def Signed (i : Mode L) (μ ν) :=
  IsSignedSpectrum s.S i.offset (s.coeff i) μ ν ∧ NullSingletonClass ν

lemma sparse : IsSparse s.S := isSparse_of_finite s.finite

lemma null_weight (f : ℝ → ℝ) : NullSingletonClass (weightMeasure volume f) :=
  ⟨fun _ => weightMeasure_absolutelyContinuous _ _ (by simp)⟩

lemma corona [Primer] (h : ∀ i, i ≠ Mode.scalar → ∃ μ ν, s.Signed i μ ν) :
    ∃ k : Corona L, k.toOxide = s := by
  have goal (i) : ∃ μ ν, s.Signed i μ ν ∧
      (i = Mode.scalar → ScalarSpectrum s.S (purePoint μ)) := by
    by_cases e : i = Mode.scalar
    · subst i
      obtain ⟨μ,hμ⟩ := Primer.scalar s.S s.finite
      have hp := hμ.to_pair s.sparse
      refine ⟨_,_,⟨hp.signed,null_weight _⟩,fun _ => ?_⟩
      suffices purePoint (μ + weightMeasure volume (fun t => -scalarResidual s.S t)) = μ from
        this.symm ▸ hμ
      have ht := hp.signed.pos
      have := Measure.isLocallyFiniteMeasure_of_hasTemperateGrowth
        (μ + weightMeasure volume (fun t => -scalarResidual s.S t))
      apply (purePoint_pure _).ext ⟨_,hp.countable,Measure.support_mem_ae⟩
      intro t
      have := null_weight (fun t => -scalarResidual s.S t)
      simp [purePoint_singleton]
    · obtain ⟨_,_,k⟩ := h i e
      exact ⟨_,_,k,fun he => (e he).elim⟩
  choose μ ν k hk using goal
  exact ⟨⟨s,_,_,fun i => (k i).1,fun i => (k i).2,hk _ rfl⟩,rfl⟩

end Oxide

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
