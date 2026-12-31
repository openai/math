module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Needle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Glow
import OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl.Local
import OAI.NumberTheory.Langlands.GaloisReciprocity.StationAPI.StationClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.ConcertProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.ForwardClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.StockClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.EvalGapKit
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveSpectrum
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SpCylClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveComponent.Result
import OAI.NumberTheory.Langlands.FundamentalCurve.TowerClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveStabCompat.StabCompat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.ClosureAge
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ETape.SlotsEmitterClosure
import OAI.NumberTheory.Langlands.PNT.Hecke
import OAI.NumberTheory.Langlands.PNT.ClosureDensity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveGroupingKit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.HaveHorizonFrob
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveCanSpec.CanSpecClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Finish.Spindle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.ColorTheory.ColorFinal
import OAI.NumberTheory.Langlands.Base.PalettesBase

/-!
# Vinyl: Spin, Light
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl

open ArithmeticIntersections _root_.Filter
open Arith Mixed
open FundamentalCurve

theorem light : Light := by
  have := haveGroupingKit
  have := HaveTiltTrick.proved
  have := HaveCanSpec.proved
  have := haveHorizonFrob
  have := Finish.haveSpindle
  have := ColorTheory.proved
  intro B _
  obtain ⟨s, hs⟩ := HaveSpindle.exists_spindle B
  have e := hs.closes B.palGood
  refine ⟨inferInstance, _, e.valid, rfl, ?_⟩
  intro R d
  exact ⟨_, shines _ _ (soundCheck d) _ e.valid rfl
    (e.color (Set.mem_univ d.F)) (e.clustered trivial)⟩

theorem press : Press := by
  exact @via_song StationAPI.proved

theorem spin : Spin := by
  have := HaveStabCompat.proved
  have := HaveSpectrum.proved
  have := EvalGapKit.proved
  have := Arith.TangentAPI.proved
  have := Fwd.stock
  have := haveGroupingKit
  have := haveHorizonFrob
  have := PNT.frobeniusDensity
  have := HaveTower.proved
  have := HaveComponent.proved
  have := ETape.slotRichAPI
  have := ConcertAPI.proved
  have := PNT.primeTheorem
  exact @spinning _ _ _ _ _ _ _ @Fwd.Pose.result binLaw (@artLift _ _ _ _ _)
    (by intro B _ T _; exact Fwd.Pose.stabilizedCore T)

theorem Disc.unique_sound {R : Type} (d e : Disc R)
    (h : ∀ᶠ v in Filter.cofinite, d.sound v 1 = e.sound v 1) : d = e := by
  have := PNT.frobeniusDensity
  exact d.unique e h

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vinyl
