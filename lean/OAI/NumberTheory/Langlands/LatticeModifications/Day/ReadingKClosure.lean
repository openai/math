module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Plaza.Station.Vertex
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.EquinoxLaw.EquinoxClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Weather
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AuraDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.SpireClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Glistens.GlistenClosure
import OAI.NumberTheory.Langlands.Stock.StepProof
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure

/-!
# Day ingredients for the K specification

* PK qualification including activation of the criterion for bonds.
* KReady at Twinkle (thus in particular given Season).

-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open ArithmeticIntersections Arith Solo Stay Issued Supply ArithmeticShtukas Choreo _root_.Filter Pair Illum
open scoped AG.Concrete Concrete

set_option autoImplicit false

theorem pkReady [DayKit] [Reamp.{0}] :
    ∀ᶠ z in daytime,
      ∀ {P : Stay z.W} {a : z.S.QuakeShape} {t : Terrain P.l fun _ => a}
        {θ : Tune P.l a} {j : ℚ} {I : Type} {U : UFrame I} {d : Deck U} {m},
        P.Scene t θ j z.d → (P.pulp t).RankDeck θ.pair.face d m →
        P.seat.sys.Attained →
        Qualified t θ j z.d d m ∧ P.playing.W.Inert ∧
          SprintKit ∧ Lander.PrintedKit ∧ Stock.StepLaw ∧
          ∀ {r C}, P.Bond t θ j U d m r C → P.Vouches t θ j U d m r C := by
  filter_upwards [weather, aura, vouches] with z de au v
  intro P a t θ j I U d m sc ra att
  let := de.1
  refine ⟨⟨sc, ra, (P.pulp t).certified sc.vi, au⟩, ?_, sprintKit, Lander.printedKit,
    Stock.stepLaw, fun b => v sc b⟩
  have mass : P.seat.sys.mass = _ := (funext P.turn.mass_eq).trans
    (Palace.Excellent.mass (W := z.W) P.p P.e)
  exact ((Glistens.proved z.W).bright_plus P.seat mass att).1.inert

theorem kReady [DayKit] [Reamp.{0}] [DG.Db.Law] :
    ∀ᶠ z in daytime,
      ∀ {I : Type} {U : UFrame I} {H : Plaza.Station z.W U} {C c},
        H.Serves z.d z.r C → H.Twinkle c C.area → H.KReady z.d z.r C c := by
  filter_upwards [pkReady] with z h
  intro I U H C c s t
  obtain ⟨q, i, spr, pri, st, v⟩ :=
    h s.toSite.scene s.toSite.rank s.attained
  let := EquinoxLaw.proved
  exact Plaza.Station.kReady s t q.certified i q.glow (v s.bond)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
