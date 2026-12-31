module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.StageFactory.Factory
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slide.Charged
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.House.Built.Theater
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Terrace.Ready
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tender.Clock
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.Pool
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.PriceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.SurfaceClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Var.FacetGrowth
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Integrality
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Repetition
import OAI.NumberTheory.Langlands.FundamentalCurve.MatrixVolume.Mixed
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.RadioNozzle
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ChargeTensorClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Entangle.EnergyTheory.EnergyClosure

/-!
# Factory from sliding
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open ArithmeticIntersections Arith Spindle Tender

variable [Slide.Theorem.{0,0,0}] [Slide.ChargedTheorem.{0,0,0}]

section

variable {I J : Type} {U : UFrame I} {V : UFrame J} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] [TopologicalSpace G] [T2Space G] [CompactSpace G]
  {D : R.wires.SubRightAct (TimeGroup G)}
  {M : ModeAlg} {L : Arc M (Clear U R)}
  {Q : Vault D L} {g : Gallery L}

variable [SurfaceTheorem] [HeraldTheorem] [PriceTheorem] [GrowthTheorem]
  [Entangle.EnergyTheory.{0}] [OnClock D] [NozzleAPI] [ChargeTensorAPI]

private theorem finish [U.CI] (P : Terrace Q g V) : HasOuter M D Q.π U :=
  ⟨_, _, _, P.rack,P.rig P.manor.pair,P.built.sky,P.bench, ⟨_, P.amp_eq⟩,
    P.built.valid Q.variation, P.ready P.built.tested⟩

private theorem buildStage {π : TimeGroup G → M.Mat} (cp : Continuous π)
    (un : ∀ z, π z * star (π z) = 1) (kit : HasKit M D π) : HasStage M D π := by
  obtain ⟨I,U,P,S,T,B,H,ci,h,y,z⟩ := kit
  let A : Arc M (Clear U R) := ⟨P,S,B,T,h,y,(GrowthTheorem.result h).1⟩
  let Q : Vault D A := ⟨π,H,z,cp,un⟩
  obtain ⟨_,_,⟨t⟩⟩ := Terrace.obtain_terrace Q ⟨Classical.choice (M.pool_nonempty _)⟩
  exact ⟨I,U,ci, finish t⟩

end

public theorem StageFactory.ofSliding : StageFactory := by
  have := MatrixVolume.integralityTheorem
  have := MatrixVolume.mixedTheorem
  have := MatrixVolume.repetitionTheorem
  have : HeraldTheorem := ⟨fun D => D.herald⟩
  have := growthTheorem
  have := surfaceClosure
  have := priceClosure
  have := ChargeTensorAPI.proved
  have := nozzleAPI
  have := Entangle.EnergyTheory.proved.{0}
  constructor
  intro _ R _ G _ _ _ _ _ M _ _ _ opt
  have := Tender.onClock opt
  exact buildStage

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
