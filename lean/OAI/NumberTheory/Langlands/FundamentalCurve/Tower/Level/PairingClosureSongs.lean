module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.PairingSongs
public import OAI.NumberTheory.Langlands.ED.Division.DivisionLaws
public import OAI.NumberTheory.Langlands.ED.PencilExtension
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CrescendoFull
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieRow.Row
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveLieLoop.Loop
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.TowerConclusion
import OAI.NumberTheory.Langlands.Base.BaseScalar
import OAI.NumberTheory.Langlands.Base.Coherent
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Transverse
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveCompact.Compact
import OAI.NumberTheory.Langlands.FundamentalCurve.Spot
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveWindowDepth.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ResolutionAPI.DryClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedUniqueAPI.UniqueClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Widen
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.WideRow

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED
open ArithmeticIntersections Arith

public theorem songs_spine [Division] [Division.Laws] [PencilExtension.{0}]
    {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (L : T.Level) [L.CompactLaws] (v : Nat.Primes) :
    L.Songs v := by
  let := HaveLieRow.proved
  let := HaveLieLoop.proved
  let := HaveSpectrum.proved
  let := HaveCompact.proved
  refine songs_of_lie T.heightConclusion.toCoherentHeight ?_ L v
  let := T.feeLift_proved
  let := HaveSpot.proved
  let := HaveWindowDepth.proved
  let := ResolutionAPI.proved_false
  let := BasedUniqueAPI.proved
  intro q
  obtain ⟨m, hm⟩ := exists_wider (le_full (lie q))
  refine ⟨m.bundle, ?_, ?_⟩
  · intro A C p e b move
    exact move.map_one (routing_rise (le_full (lie q)) hm)
  · intro D h
    have hs := B.heightScalar_valid
    exact ⟨D.post m.bundleAF, wide_horizontal hs h, fun _ => rfl,
      fun _ _ e => (wide_rowDefect hs hm h 1 e).symm⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
