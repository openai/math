module

public import OAI.NumberTheory.Langlands.MotionProjection
public import OAI.NumberTheory.Langlands.KernelDefs
public import OAI.NumberTheory.Langlands.LocalWeil.Measurable
public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.FundamentalCurve.SliceLaw

/-! The slice law on the canonical Weil quotient. -/

public section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve

open _root_.MeasureTheory

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  [MeasurableSpace K] [BorelSpace K] [SecondCountableTopology K] [HasContact K]
  [StabProjection K]

/-- A slice projects to Haar probability on the inertia coset. -/
class FundamentalCurve.SliceHaar : Prop where
  law {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F} {v : FinPlace F}
    (P : Prolong K ι v) (j : ℕ+) :
    (P.primeSlice j).map P.toWeil = WeilDegree.degHaar _ (j : ℕ)

variable [h : SliceHaar K]
include h

variable {K} in
theorem Prolong.map_primeSlice {F : Type} [Field F] [NumberField F] {ι : ClosureHom ℚ F}
    {v : FinPlace F} (P : Prolong K ι v) (j : ℕ+) :
    (P.primeSlice j).map P.toWeil = WeilDegree.degHaar _ (j : ℕ) :=
  SliceHaar.law P j

theorem FundamentalCurve.SliceNorm.of_haar : SliceNorm K where
  prob P j := by
    constructor
    rw [← Set.preimage_univ (f := P.toWeil),
      ← Measure.map_apply (map_continuous P.toWeil).measurable MeasurableSet.univ,
      P.map_primeSlice, WeilDegree.degHaar,
      Measure.map_apply (measurable_const_mul _) MeasurableSet.univ]
    simp

end OAI.NumberTheory.Langlands
