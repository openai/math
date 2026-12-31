module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Beam
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Post
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Returns

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Pulp.Cruise
import OAI.NumberTheory.Langlands.LatticeModifications.Costume.CandelSurface
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ReturnBrilliant
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ReturnScale
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Age.AgeFacts

/-!
# A sky over all ranked decks

Issue Gusts from the horizontal returns along a lifted calendar.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  {W : Palace S}

variable [VelocityKit.{0}] [Reamp.{0}] [Serre.Available.{0}]

open XP

namespace Pulp

variable {I : Type} {U : UFrame I}
  {P : Pulp W} {g : Face} {pol : P.act.Polished}

structure Kite (P : Pulp W) (pol : P.act.Polished) (g : Face)
    (U : UFrame I) (m : (P.seat.script.theme I).Records) where
  J : Type
  V : UFrame J
  b : U.Branch V
  w : J → ℝ
  far : b.Far w
  e : Deck V
  n : (P.script.theme J).Records
  tgt : P.ActDeck g e n w
  air : (P.shift pol b w).Air (P.seat.dials I)
    ((P.plate pol).buttons w) P.degree g m n (P.toll g)

variable {d : Deck U} {m : (P.seat.script.theme I).Records}

lemma Duty.raise [CableKit] (h : P.Duty pol)
    (src : P.RankDeck g d m) : Nonempty (Kite P pol g U m) := by
  let Y : UFrame ℝ := ⟨Ultrafilter.of atTop⟩
  let V := U.bind (fun _ => Y)
  let b : U.Branch V := .left _ _
  let w : (Σ _ : I, ℝ) → ℝ := Sigma.snd
  have far : b.Far w :=
    .of_forall fun _ _ h => Ultrafilter.of_le atTop h
  let r := U.leftPlayback (fun _ => Y)
  have sy := src.under.valid.sync_play r
  obtain ⟨n,tgt,air⟩ := h.lift far src (src.toOnDeck.play r) sy
  exact ⟨⟨_,V,b,w,far,d.play r,n,tgt,air⟩⟩

namespace Kite

variable (k : Kite P pol g U m)

lemma ci : k.V.CI := ⟨_, tendsto_nat_floor_atTop.comp k.far.lim⟩

abbrev c := (P.shift pol k.b k.w).calendar

lemma matched : k.c.Match m k.n :=
  k.air.ignited.stable.accepts k.air.links k.air.src.choose_spec.sound k.air.tgt.choose_spec.sound

lemma accord (h : P.Duty pol) (src : P.RankDeck g d m) :
    Accord k.c g m k.n (P.toll g) := by
  have old := src.age h.toAwake
  have dst := k.tgt.age h.toFits h.warm
  have rate := (h.toFits.brief k.b).quotients.sub src.sub
  exact XP.accord old.aboard old.lamp dst.aboard dst.lamp k.matched
    (calibratedYears (h.toFits.fueled _) src.ok)
    (calibratedYears (P.target_fueled _) k.tgt.ok) rate

variable [W.Installed] [W.Equipped] [RankQuotients.{0}]

lemma twinkles (h : P.Duty pol) (o : P.seat.Opals) :
    Twinkles k.c g (P.seat.lights o I) (P.glimmer pol o k.w) m k.n :=
  (h.radiate k.far ..).1

lemma plashes (h : P.Duty pol) (o : P.seat.Opals) :
    Plashes k.c g (P.seat.lights o I) (P.glimmer pol o k.w) m k.n :=
  (h.radiate k.far ..).2

end Kite

variable [W.Equipped]

lemma surface (h : P.Duty pol) (src : P.RankDeck g d m)
    (o : P.seat.Opals) (a : ℚ) :
    Surface (P.seat.lights o I) U g a m :=
  Costume.Yearly.Treasuries.surface (x := P.seat.actors I)
    (fun _ => P.seat.bank o) (fun _ => ()) W.foundryReady.on
    (fun i => ((src.age h.toAwake).lamp i).toFull)
    (.of_forall fun _ => h.ready.toStaffed) _ _ _

end Pulp

open Pulp

theorem gusts (W : Palace S)
    [W.Installed] [W.Equipped] [RankQuotients.{0}] [CableKit] (peel : Peeling) :
    Gusts W where
  gust {P _} h := {
    loft := by
      intro g o a r s
      refine ⟨?_⟩
      intro I U d m src
      obtain ⟨k⟩ := h.raise src
      have b := s.brilliance k.tgt
      have u := (k.accord h src)
      obtain ⟨_,hu⟩ := b.lit.unary
      rw [show P.toll g = _ from _root_.OAI.NumberTheory.Langlands.ArithmeticShtukas.slotScale_single _ hu] at u
      exact u.brilliant peel (surface h src o a) (k.twinkles h o) (k.plashes h o) b
    quoin := by
      intro g o o' x y z away I U d m src
      obtain ⟨k⟩ := h.raise src
      exact (k.accord h src).quoin (k.twinkles h o) (k.twinkles h o') (away k.tgt)
    cloven := by
      intro g o o' o'' x y away I U d m src
      obtain ⟨k⟩ := h.raise src
      exact (k.accord h src).cloven (k.twinkles h o) (k.twinkles h o') (k.twinkles h o'')
        (away k.tgt)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
