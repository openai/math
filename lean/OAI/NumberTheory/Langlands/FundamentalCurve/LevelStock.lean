module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LieStock
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.LevelBuild
import OAI.NumberTheory.Langlands.OrbitsRestrict
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic

/-! Assemble tower orbit stock. -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower.Level

variable [LieOrbitAPI] {B : Base} [B.Valid] {T : Tower B} [T.Valid]

theorem levelStock [B.R.Ambient] [SlopeTensor B.R] [TotalOnKit B.R]
    [PrelimTheory] [ArtinLevelAPI] [SceneAPI] [HaveDepthPair] [BasedLiftAPI false]
    [BasedUniqueAPI] [BasedTestAPI] [ResolutionAPI false] [EvalPointKit B.R]
    [HaveSpectrum] [TowerCompletionAPI] [LevelCoverAPI] [TransitionAPI]
    [LieQuotientSeparationAPI] (L : T.Level) : OrbitStock B L.D := by
  cases L with
  | lie q => exact LieOrbitAPI.lie (G := q.G) (T.isLevel q)
  | full =>
    have n := ArtinLevelAPI.level B ScalarArtin.F
    have q := T.proj_proj n
    refine orbitStock (D := T.D) full.structured T.complete.scales (q.quotient n)
      q.timePreserving.fst (q.quotientPoints n) (LieOrbitAPI.lie n).toCompactPrinciple ?_
    intro x hx z hz
    have e (r : LieQuotient T.K) : TimeGroup.map r.proj z = 1 :=
      let h := quotientPoints (le_full (lie r))
      (LieOrbitAPI.lie (T.isLevel r)).wandering
        ((h.isCompact_orbit_restrict_iff x).not.mpr hx)
        _ ((h.smul z x).symm.trans (congrArg _ hz))
    have e0 := congrArg Prod.fst (e ⊥)
    exact Prod.ext e0 (LieQuotientSeparationAPI.ext fun r => by
      rw [Prod.snd_one,map_one]; exact congrArg Prod.snd (e r))

end OAI.NumberTheory.Langlands.FundamentalCurve
