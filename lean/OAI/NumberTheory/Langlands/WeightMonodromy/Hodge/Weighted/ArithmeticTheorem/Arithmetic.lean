module

public import OAI.NumberTheory.Langlands.FRep.Geometric
public import OAI.NumberTheory.Langlands.FRep.HT
public import OAI.NumberTheory.Langlands.FRep.TraceDefs
public import OAI.NumberTheory.Langlands.PrimeDensity

/-!
# Arithmetic trace bound implies geometricity and effectivity

API with the trace formulation and density-zero exceptions.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.Filter

class ArithmeticTheorem [PeriodRings] : Prop where
  bound {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      {X : FRep (QpBar p) (AbsGal F)} (ok : X.TraceOK)
      (ι : AlgClosure ℚ →+* QpBar p) (E : IntermediateField ℚ (AlgClosure ℚ))
      (he : FiniteDimensional ℚ E) (m : ℕ) (hm : 0 < m) (C β : ℝ)
      (h : ∀ᶠ v in primeDensityPlaces F,
        ∃ t ∈ E, X.aFrobTrace v = ι t ∧ IsIntegral ℤ (m * t) ∧ AllNormLe t (C * (v.q : ℝ) ^ β)) :
    X.Geometric ∧ X.Effective

namespace ArithmeticTheorem

variable [PeriodRings] [ArithmeticTheorem]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}
  {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

theorem arithmetic (ok : X.TraceOK) (h : X.ArithmeticBound ι E β) :
    X.Geometric ∧ X.Effective :=
  let ⟨m, hm, C, _, hb⟩ := h.bound
  bound ok ι E h.finite m hm C β (hb.filter_mono primeDensityPlaces_le_degreeOne)

theorem integral (ok : X.TraceOK) (h : X.IntegralBound ι E β) :
    X.Geometric ∧ X.Effective := by
  obtain ⟨C, _, hb⟩ := h.bound
  apply bound ok ι E h.finite 1 (by decide) C β
  simpa only [Nat.cast_one, one_mul] using hb.filter_mono primeDensityPlaces_le_degreeOne

end ArithmeticTheorem
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
