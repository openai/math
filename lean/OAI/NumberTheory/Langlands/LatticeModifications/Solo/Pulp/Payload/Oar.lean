module

public import OAI.NumberTheory.Langlands.UFrame.Branch.Loom
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Stow
public import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip.SlipSample
import OAI.NumberTheory.Langlands.LatticeModifications.Rush.Film.Tariff.Slip.SlipRepeat
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.SleeveRule

/-!
# Replay on the loom over each rank year
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Payload

open ArithmeticIntersections Arith Supply Emission Couture Filter
open Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair Illum DG

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]
  {W : Palace S}

variable {I J : Type} {U : UFrame I} {V : UFrame J}

variable {P : Pulp W} {pol : P.act.Polished} {c : Seal.Mode}
  {t : P.Tariff pol c} {G : Face} {i : P.SeatPad U}
  {b : U.Branch V} {w : J → ℝ} {z : G → ℂ} {L : ℝ}

open Loop _root_.CategoryTheory

lemma chime (h : P.Payload pol t G z L)
    [U.CI] (hi : (P.patch I).Fits ⊤ G P.face i) :
    Ringing U P.seat.year P.seat.buttons P.degree P.ask G P.face :=
  have sub := hi.pal.1.trans hi.pal.2
  ⟨inferInstance,
   ⟨(h.duty.dawn U).sunrise ⊤,h.ne,sub⟩,
   ⟨(h.duty.dawn (two U)).sunrise ⊤,h.ne,sub⟩⟩

local notation "D" => bareDepot W.bg.N.op c

abbrev shadow (t : P.Tariff pol c) (G : Face) (b : U.Branch V) (w : J → ℝ)
    (i : P.SeatPad U) (k : I) :=
  P.salary pol t G (b.weft k) (w ∘ b.warpBase ∘ fun j => ⟨k,j⟩) i

variable [BareLaw] [Price.InitialAPI] [Theme.GrowLaw] [CableKit]
    [BookLaw] [SplitLaw]

lemma sleeve (h : P.Payload pol t G z L) [U.CI]
    (far : b.Far w) (hi : (P.patch I).Fits ⊤ G P.face i) :
    Lab.Venue.Sleeve U (fun _ => (D).hub (P.seat.years I) G i) (P.payStar.accel c P.ask G P.face i)
      (P.salary pol t G b w i) (shadow t G b w i) := by
  let q := w ∘ b.warpBase
  have slow := (h.chime hi).slow_fits hi
  have fast := (h.chime hi).fast_fits hi
  have vi := hi.in_time
  have wide := far.replay
  have s : Lab.Venue.Sleeve U (fun _ => (D).hub (P.seat.years I) G i)
      ((D).scan (P.seat.years _) (.id (two U)) G (right i).data)
      (P.salary pol t G b.warp q (right i)) (shadow t G b w i) :=
    (h.slip wide fast).sample (f := .id (two U)) (z := .id b.loom)
      (b' := b.weft) (r' := fun _ => P.toll G) (t := fun _ => i.tempo)
      (bareLaw _ _) inferInstance Function.bijective_id Function.bijective_id
      ⟨_,P.toll_pos G,tendsto_const_nhds⟩ (.of_forall fun _ => vi.sample U _)
      (.of_forall b.shuttle) (far.viewReplay.mono fun _ hk => h.slip hk hi)
  let u := (D).walk (P.seat.years _) (P.patch _) G P.face (left i) (right i)
  have e : u.pull (P.salary pol t G b.warp q (right i)) =
      P.salary pol t G b.warp q (left i) :=
    (h.counter wide fast).walk (bareLaw _ _) slow fast (cross hi hi)
  have r := s.pre u
  rw [e] at r
  let v : ((D).hub (P.seat.years I) G i).C ⟶ ((D).hub (P.seat.years _) G (left i)).C :=
    (D).echo (P.seat.years _) (Loop.slow U) G i.data
  have e' : v.pull (P.salary pol t G b.warp q (left i)) =
      P.salary pol t G b w i :=
    (h.slip far hi).repeat_charge (z := b.warpBase) (bareLaw _ _) (vi.sync_left _)
      b.unweave (h.slip wide slow)
  have p := r.pre v
  rw [e'] at p
  exact p

end OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Payload
