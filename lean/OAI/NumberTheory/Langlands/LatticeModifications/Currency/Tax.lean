module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.PowerAPI
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.WireRealizationClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.Boost
import OAI.NumberTheory.Langlands.Transverse.Tails.TailsOp
import OAI.NumberTheory.Langlands.UniversalTransverse.ScaleLength
import OAI.NumberTheory.Langlands.Law.JoinClosure
import OAI.NumberTheory.Langlands.Law.EnvelopeClosure
import OAI.NumberTheory.Langlands.Law.AttainClosure
import OAI.NumberTheory.Langlands.Transverse.BaseStrongOpAPI.StrongOpClosure
import OAI.NumberTheory.Langlands.Transverse.BaseTailsAPI.BaseClosure
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Retrolaw.SeedLaw.SeedClosure

/-!
# Current and level comparison available for horizontal levels

These lemmas supply auxiliary coefficient premises in the Currency variant.

`level_current`: completeness enough; follows the same route as
`Solo.GlistenProof`/`Couture.Hallway.BrightProof`, no need for a RankDress.

Square: on opposite horizontal models any inclusion has a tensor,
length-preserving exact lift (`WireSquare`, giving a `Currency.Tax`)
respecting the actual cuts.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open ArithmeticShtukas.Retrolaw
open Transverse

variable {B : Base} [B.R.NeutralTensor] {S T : WireSys B.R.N}

/-- Coefficient models on opposites exist for systems of horizontal cuts. -/
public theorem level_model (i : S.Emb B.R.wires) : Nonempty S.op.Model := by
  have := i.independent
  have := HasWireRealizations.proved.{0}
  infer_instance

/-- Availability of a coefficient comparison at any level inclusion. -/
public theorem level_square (i : S.Emb T) (m : S.op.Model) (n : T.op.Model) :
    ∃ v : WireSquare m.wire n.wire, v.cut.comp m.cut = n.cut.comp i.op := by
  have := HasWireExtensions.proved.{0}
  exact m.liftModel n i.op

/-- Availability of power-law and battery tools at a horizontal level. -/
public theorem level_current [B.Valid] [S.Complete] (i : S.Emb B.R.wires)
    (m : S.op.Model) :
    Pair.Current m.cat ∧ Stocked m := by
  have := BaseStrongOpAPI.proved
  have := BaseTailsAPI.proved
  have := SeedLaw.proved
  have h (X : B.R.N.op) : len _ (m.wire X) = len _ X :=
    (m.len_eq X).trans <| (S.mass_op X.unop).trans <| (i.mass_eq _).trans
      (WireSys.mass_ofCategory _ (B.R.nGen X.unop))
  have t : Strong (len B.R.N.op) := BaseStrongOpAPI.strong B
  have r := stocked m (t.universal.scales_of_length h) t
    (BaseTailsAPI.tails B).op (SeedLaw.seed B)
  have := r.allLengths
  have j : Law.JoinPrinciple m.cat := Law.JoinAPI.join r.hasSeed
  exact ⟨⟨j, Law.AttainAPI.attains r.hasSeed r.batteryRich, Law.CoupleAPI.couples j⟩, r⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Currency
