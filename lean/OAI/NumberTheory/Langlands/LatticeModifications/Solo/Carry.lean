module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Payload.Oar
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Song
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Shot.DirectMileage

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Applause
import OAI.NumberTheory.Langlands.FunctorStrict
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.SleeveRule

/-!
# Salary replay
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture _root_.Filter
open Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair Illum DG

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable [W.Excellent] [Morning W]
variable [BareLaw] [Price.InitialAPI] [Theme.GrowLaw] [CableKit] [BookLaw]

local notation "N₀" => W.B.R.N.op

namespace Pulp

variable {P : Pulp W} {pol : P.act.Polished} {c : Seal.Mode}
  {t : P.Tariff pol c} {G : Face} {i : P.SeatPad U}
  {b : U.Branch V} {w : J → ℝ} {z : G → ℂ} {L : ℝ}

abbrev humYears (P : Pulp W) (I : Type) : (P.seat.years I).Hum (.id W.B.R.N.op) :=
  fun _ => P.sings

variable [DriveLaw W.B.R.N.op] [CurtainLaw W.B.R.N.op] [SampleMileage W.B.R.N.op]

lemma Payload.ribbon (h : P.Payload pol t G z L)
    [U.CI] (hi : (P.patch I).Fits ⊤ G P.face i)
    (pay : P.PayRibbon pol t G)
    (far : b.Far w) :
    P.salary pol t G b w i ∈ ((P.humYears I).pad c G i).ribbon := by
  have r := (h.counter far hi).receipt hi
  exact r.shot.ribbon (P.humYears I) (fun _ => P.hymn pol _) r.pocket
    ((far.lim.eventually (eventually_ge_atTop 1)).mono fun _ ht => pay ht)

variable [CastLaw] [CanvasLaw] [RideLaw] [Law.Calc] [Law.PortCriterion]
    [PIT.Rollout.Tools] [InvitationLaw] [DayLaw] [AllLengths W.B.R.N.op] [Db.Law]

lemma Payload.windward (h : P.Payload pol t G z L)
    [U.CI] (hi : (P.patch I).Fits ⊤ G P.face i)
    (pay : P.PayRibbon pol t G)
    (far : b.Far w) :
    P.Windward pol t G i (P.salary pol t G b w i) := by
  let f := P.payStar
  have g := (h.chime hi).once.grown hi
  let rail := (P.humYears I).pad c G i
  have warm : rail.Warm := g.warm _ _
  constructor
  · intro x e k z hz
    have greet : Greeting ((TFun.id N₀).seq f.t) := by
      rw [TFun.id_seq]
      exact Morning.dawn P
    obtain ⟨d,age⟩ := g
    have ho := applause age greet warm x k.toCamera
    rw [TFun.id_seq] at ho
    exact h.ribbon hi pay far ho z hz
  · intro z L v X
    obtain ⟨_,a⟩ := warm
    have staff := rail.staffed a
    have := staff.finite
    have h' : P.Payload pol t G z L := ⟨v,h.duty,h.ne⟩
    have bd := (h'.budget far hi).funds X
    erw [staff.bench.fare_eq v.tube X] at bd
    exact bd

end Pulp

variable [CastLaw] [CanvasLaw] [RideLaw] [Law.Calc] [Law.PortCriterion]
    [PIT.Rollout.Tools] [InvitationLaw] [DayLaw] [SplitLaw]

theorem ferryCrossing
    (mileage : Law.JoinPrinciple N₀ → DriveLaw N₀ ∧ SampleMileage N₀)
    (curtain : Law.JoinPrinciple N₀ → CurtainLaw N₀) : Ferry W where
  lease D pol := fun _ w _ => (D.hymn pol w).rote
  budget duty ne far hi take := Pulp.Payload.budget ⟨take,duty,ne⟩ far hi
  cross _ {P pol c t G I J U V b w i z L} _ duty ne far hi att pay take := by
    classical
    have := Morning.neutralLengths (W := W)
    obtain ⟨_,_⟩ := mileage (Morning.dawn P).join
    have := curtain (Morning.dawn P).join
    have h : P.Payload pol t G z L := ⟨take,duty,ne⟩
    let y := Pulp.Payload.shadow t G b w i
    let Good (a : I) := P.Windward pol t G i (y a)
    have good : ∀ᶠ a in U.f, Good a :=
      far.viewReplay.mono fun _ => h.windward hi pay
    let ψ (a : I) := if Good a then y a else P.salary pol t G b w i
    have ok := h.windward hi pay far
    have s := (h.sleeve far hi).congr (y := ψ) (good.mono fun _ ha => (ite_eq_left ha).symm)
    refine ⟨ψ,Morning.bright P att,Morning.dawn P,inferInstance,h.chime hi,
      (fun _ _ i => s.tendsto i.some),ok,fun a => ?_,
      good.mono fun a ha => show ψ a = y a from ite_eq_left ha⟩
    unfold ψ
    split
    · assumption
    exact ok

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
