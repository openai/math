module

public import OAI.NumberTheory.Langlands.FundamentalCurve.DeepDiagonal
public import OAI.NumberTheory.Langlands.FundamentalCurve.BandContact
public import OAI.NumberTheory.Langlands.FundamentalCurve.FreshCollision
import OAI.NumberTheory.Langlands.FundamentalCurve.ContactClosureContacts
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveRestoration.Restoration
import OAI.NumberTheory.Langlands.FundamentalCurve.LevelSourceAPI.Source
import OAI.NumberTheory.Langlands.FundamentalCurve.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.CompletionClosure
import OAI.NumberTheory.Langlands.Base.Ballot
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.NeedleProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DeepProof
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Diagonal.FreshProof
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChamberClosure
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileTrace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.HaveTiltTrick.TiltTrickClosure
import OAI.NumberTheory.Langlands.BaseAmbient
import OAI.NumberTheory.Langlands.ArithmeticIntersections.ClosureKernel
import OAI.NumberTheory.Langlands.FundamentalCurve.GammaAPI.GammaClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Atlas
import OAI.NumberTheory.Langlands.FundamentalCurve.JetLevelAPI.Setup
import OAI.NumberTheory.Langlands.FundamentalCurve.HaveDiagActual.DiagActual

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower

attribute [local instance]
  HaveContact.proved
  HaveRestoration.proved
  LevelSourceAPI.proved
  ActiveAPI.proved
  TowerCompletionAPI.proved
  Base.BallotAPI.proved
  ChamberGrade.proved
  TraceKit.proved
  HaveTiltTrick.proved
  KernelAPI.proved
  GammaAPI.proved
  HaveAtlas.proved
  JetLevelAPI.proved
  HaveDiagActual.proved

theorem DeepDiagonalAPI.proved : DeepDiagonalAPI := by
  exact ⟨fun d _ => deep_of_needle d Needle.proved⟩

theorem BandContactAPI.proved : BandContactAPI := by
  constructor
  intro B _ _ T _ _ A _ J _ y i hi w hw x u hb h
  exact A.band_contact hw Halo.proved Needle.proved hi hb h

theorem FreshCollisionAPI.proved : FreshCollisionAPI := by
  constructor
  intro B _ _ T _ _ J _ y e _ d _ i hi
  exact d.fresh_of_halo Halo.proved hi

end OAI.NumberTheory.Langlands.FundamentalCurve
