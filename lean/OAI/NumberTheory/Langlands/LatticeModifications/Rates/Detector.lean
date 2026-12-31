module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Smog
public import OAI.NumberTheory.Langlands.DiffLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Sensor tests

In the mask interfaces, sufficient criteria for the coverage containment
(`Witness`) and for the containment used in pricing (`Encloses`, plus
sparsity).

The *detector cuts* used to make the mask kernel need not be the pruning
cuts themselves: Gaussian alignment of the associated scores will do.
For a specialization of a sum, need only incidence with each term and
the rank upper bound.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates
open Real ProbabilityTheory
open scoped Ac NNReal

section score
variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]

/-- Centered Gaussian difference with variance at most V. -/
def Similar (V : ℝ) (f g : Score L) : Prop :=
  ∃ v : ℝ≥0, v.val ≤ V ∧ f.diffLaw g = gaussianReal 0 v

/-- Sensor cut at bank energy E; loss w targeted for pricing.
Coverage can use loss first decreased by `2/B^10`. -/
def sensorCut (B E w : ℝ) (f : Score L) : L :=
  f.ge (E-w+1/B^10)

end score

variable [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C]
  [Measured C] [LengthComplete C]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
  (D : Vox A p C)

variable {L : Lab K}

/-- A sensor present in the kernel. -/
def Witness (m : Micro) (B E : ℝ) (k : D.cuts L) (y : Echo D.geo L) (w : ℝ) : Prop :=
  ∃ f : Score (D.cuts L),
    Similar (1/B^50 / workerClock m) f (D.score y) ∧
    sensorCut B E w f ≤ k

/-- Incidence and rank for a net of sensors specializing inside k. -/
def Encloses (m : Micro) (B E : ℝ) (k : D.cuts L) (n : Net D.geo L) : Prop :=
  ∃ f : n.Idx → Score (D.cuts L),
    (∀ i, Similar (1/B^50 / workerClock m) (f i) (D.score (n.ray i))) ∧
    (∀ i, sensorCut B E (n.loss i) (f i) ≤ k) ∧
    rk k ≤ ∑ i, rk (sensorCut B E (n.loss i) (f i))

lemma Encloses.witness {D : Vox A p C} {m : Micro} {B E : ℝ} {k : D.cuts L} {n : Net D.geo L}
    (h : Encloses D m B E k n) (i : n.Idx) :
    Witness D m B E k (n.ray i) (n.loss i) :=
  let ⟨f,hf,g,_⟩ := h
  ⟨f i,hf i,g i⟩

/-- Efficacy criteria for one bank. -/
structure Detects (m : Micro) (B : ℝ) (L : Lab K) (E : ℝ) : Prop where
  hides {k : D.cuts L} {y x : Echo D.geo L} {u H l w : ℝ} :
    0 ≤ H →
    y.energy m = E →
    Witness D m B E k y w →
    Rings m B u x y (w - 2/B^10) l →
    Hides D m B u H E k x l
  haze {k : D.cuts L} {n : Net D.geo L} {H : ℝ} :
    0 ≤ H →
    n.Fits m E →
    n.Sparse m E (1/B^10) →
    Encloses D m B E k n →
    Haze D m B H E k n

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
