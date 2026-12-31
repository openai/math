module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Origin
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CompassAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.RichAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GoodAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagRetAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralEchoAPI.NeutralAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Map.DisjSpec
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HN
import OAI.NumberTheory.Langlands.Kit
import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Sponsor

/-!
# Proof for the escaped regime

As in `compass_of_tilt`, now with weaker component requirements.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open ArithmeticIntersections Arith
open scoped Ac

private theorem amp {R : Arith} [NeutralTensor R] (h : Component R) : AmpNeutral R := by
  intro X
  obtain ⟨Y, k⟩ := h.lengths.exists_len _ (R.rank_nonneg X)
  obtain ⟨P, p, ⟨e⟩⟩ := h.batteries.matching X (R.nGen Y) k.symm
  exact ⟨P, P ⊗ₒ Y, p, ⟨e.trans (R.nGenT.mul _ _)⟩⟩

public theorem prove_escape [Law.PortCriterion] [CompassAPI] [RichAPI]
    [GoodModelAPI] [LimitRetAPI] [NeutralEchoAPI] [Map.SpecAPI] :
    EscapeAPI where
  wide {_ _} _ {R T _} _ _ _ src ok l := by
    have : ∀ i, Full (R i) := fun i => (ok i).full
    have := src.full
    have := src.trim
    have := LimitRetAPI.diagRet l
    have := src.rich (NeutralEchoAPI.of_ret T)
    have := RichAPI.ready T
    exact l.external_of_sponsor l.portSurj_b
      (fun i => (component_sponsor (ok i)).some)
      (fun i => amp (ok i))
      (by intro n; exact receptive_of_tilt (CompassAPI.comparison T.based).tilt)

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
