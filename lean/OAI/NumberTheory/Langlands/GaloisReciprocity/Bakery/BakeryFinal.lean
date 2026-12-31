module

public import OAI.NumberTheory.Langlands.Period.Closure
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery
import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Forge.Hearth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Matchmaker.MatchmakerFinal
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Light
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Spindle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveSunClosure
import OAI.NumberTheory.Langlands.PlaceTowerComp
import OAI.NumberTheory.Langlands.StaticReverse
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WindCostAPI.WindCostClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.WarmAPI.WarmClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Lift.Closure
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.PatternEq
import OAI.NumberTheory.Langlands.Base.HaveDual
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveBase
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSCClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.GenesisAPI.GenesisClosure

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open WeightMonodromy

open ArithmeticIntersections Arith Mixed FundamentalCurve Stem Winding ASC.Rotor

open scoped Period.Canonical

/-- Closure for the Stem supply package. -/
theorem Bakery.proved : Bakery := by
  let := WarmAPI.proved
  let := WindCostAPI.proved
  let := Matchmaker.proved
  let := HaveTower.proved
  let := haveSC
  let := haveSun
  let := Base.haveDual
  let := Finish.haveSpindle
  let := HaveTiltTrick.proved
  let := GenesisAPI.proved
  let := Lift.globalLift
  refine Forge.strike (Forge.blaze_of (@WarmAPI.warm _)) ?_
  intro E B _ _ r _
  obtain ⟨T⟩ : Nonempty PlaceTower := inferInstance
  obtain ⟨s, d, N, G, M, hs, hd, hg, hm, hj⟩ := Mixed.light E T
  have hr : EN.HasRate N.gen 1 := hm.rate_eq
  refine ⟨_, G.weather, _, markers G, G.valid_weather hr,
    (G.regs 1).valid_mount.reverse r, ?_, ?_⟩
  · intro ℓ _ ι _ _ ρ hgeom heff F
    have hi : Interpolable ρ := by
      exact ⟨hgeom.isContinuous, hgeom.finitelyRamified, Lift.GlobalLift.interpolate ρ hgeom heff⟩
    obtain ⟨c, _, h⟩ := WindCostAPI.windCost ρ hi F
    exact ⟨c, h hs hd hg hm hj⟩
  · refine ⟨⟨fun _ => Mirror.refl .., ?_, G.neutral 1⟩⟩
    intro A B p t
    apply OrderDual.ofDual.injective
    refine (Mirror.refl_cut _).trans (congrArg r.cut ?_)
    rw [Climate.mic_mark, one_div]
    exact (congrArg (fun x => x.ge t) (send_tag G hr p _).symm).trans (ge_send ..)

end OAI.NumberTheory.Langlands.GaloisReciprocity
