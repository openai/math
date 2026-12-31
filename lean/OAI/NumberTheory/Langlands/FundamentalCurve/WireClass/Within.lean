module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Structure
public import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Thin
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Resolutions.ResolutionClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedLifts.LiftClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure

/-! Genuine horizontal inclusions for the spectrum identification. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WireClass

open ArithmeticIntersections Arith

public theorem Within.on_spectra {R : Arith} [R.NeutralTensor] {W W' : WireClass R}
    {U V : R.wires.Sub} (h : W.Within W') (l : U ≤ V) :
    (∃ i, h.Includes l i) ∧ ∀ i, h.Includes l i →
      Commutes (W := W) (W' := W') (U := U) (V := V) i.toMap := by
  have := Resolutions.proved
  have := BasedLifts.proved
  have := BasedUniqueAPI.proved
  refine ⟨h.inclusion l, fun i k x ↦ ?_⟩
  obtain ⟨e⟩ := k.commutes
  exact Point.ext fun X ↦ x.iso (e.c.app X)

end OAI.NumberTheory.Langlands.FundamentalCurve.WireClass
