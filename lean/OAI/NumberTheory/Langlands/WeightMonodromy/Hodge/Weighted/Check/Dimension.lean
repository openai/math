module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.DimensionCriterion
import OAI.NumberTheory.Langlands.FRep.PeriodBasic
import OAI.NumberTheory.Langlands.FRep.IsContinuous.FiniteModel
import OAI.NumberTheory.Langlands.FRep.LocBasic
import OAI.NumberTheory.Langlands.ClosureHom.Open

/-!
# Fidelity check: geometricity by dimensions over a finite coefficient field

The local period dimension criterion used in DF:sec:intro,
under any [PeriodRingFacts] (so in particular in Period.Canonical).
We use fixedBase naturally identified with the completion via
ClosureHom.fixedBaseEquiv (`ClosureHom.LocalLabel`) for pClosure.
See `DimensionCriterion` for the invariant space and finiteness
of its dimension.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted


set_option autoImplicit false

namespace Check

open ArithmeticGeometry.Langlands

open Module

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}

theorem exists_model (h : X.IsContinuous) :
    ∃ E : IntermediateField ℚ_[p] (QpBar p), FiniteDimensional ℚ_[p] E ∧
      ∃ Y : FRep E (AbsGal F), Y.IsContinuous ∧ (Y.baseChange (QpBar p)).Iso X :=
  h.exists_finite_model ℚ_[p]

theorem range_open (v : FinPlace F) (h : (resChar v.Comp).val = p) :
    IsOpen (Set.range (pGal v.Comp p h)) :=
  (pClosure _ _ h).isOpen_range (finite_pClosure _ _ h)

variable [PeriodRings] [PeriodRingFacts]
    {E : IntermediateField ℚ_[p] (QpBar p)} [FiniteDimensional ℚ_[p] E]
    {Y : FRep E (AbsGal F)}

/-- In particular independent of the model. -/
theorem geometric_iff (hc : X.IsContinuous) (hf : X.FinitelyRamified)
    (e : (Y.baseChange (QpBar p)).Iso X) :
    X.Geometric ↔ ∀ (v : FinPlace F) (h : (resChar v.Comp).val = p),
      finrank (fixedBase (pGal v.Comp p h)) ((Y.loc v).invariantDR (range_open v h)) =
      finrank ℚ_[p] (Y.restrictScalars ℚ_[p]) := by
  have test (v : FinPlace F) (h : (resChar v.Comp).val = p) :
      (X.loc v).DRAdmissible (pGal v.Comp p h) ↔
        (Y.loc v).DRAdmissible (pGal v.Comp p h) := by
    have iso : ((Y.loc v).baseChange (QpBar p)).Iso (X.loc v) := e.loc v
    exact iso.dRAdmissible_iff.symm.trans (FRep.dRAdmissible_baseChange_iff _)
  have t (v : FinPlace F) (h : (resChar v.Comp).val = p) :=
    (test v h).trans (FRep.dRAdmissible_iff_finrank (range_open v h) _)
  exact ⟨fun g v h => (t v h).mp ((g.loc v).dRAdmissible h),
    fun hd => ⟨hc,hf,fun v => ⟨hc.loc v,fun h => (t v h).mpr (hd v h)⟩⟩⟩

end Check
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
