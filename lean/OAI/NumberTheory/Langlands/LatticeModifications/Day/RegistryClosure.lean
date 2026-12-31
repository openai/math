module

public import OAI.NumberTheory.Langlands.LatticeModifications.Union.Calendar
public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.KH.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Union.Session
import OAI.NumberTheory.Langlands.LatticeModifications.Day.InspectorClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Inspector.EchoClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Observance.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.GlimmerClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Permit
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Filigree.Sleigh
import OAI.NumberTheory.Langlands.LatticeModifications.Day.ArcadeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LoggiaClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Listen
import OAI.NumberTheory.Langlands.LatticeModifications.MatchProof

/-!
# Activate the clockwork registry and credentials on the common day filter
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open scoped AG.Concrete Concrete
open _root_.Filter _root_.OAI.NumberTheory.Langlands.LatticeModifications.Union Observance Solo Inspector KH

theorem registry [DayKit] :
    ∀ᶠ t in daytime, Registry t.W t.d t.r t.c ∧
      ∀ (A : Solo.Donor t.W)
        (h : A.act.Warranty t.W.shop A.l (t.W.fleet A.p)),
        Permit t.d t.c h ∧ EchoAPI t.d t.c h ∧ Relay A.out A.l := by
  let := Lander.printedKit
  -- Clinic activation patterned after tangent activation.
  have clinic : ∀ᶠ t in daytime, ∀ (o : Outpost t.W.bg) (l : t.S.Scope o.p),
      t.W.good o l → Filigree.Clinic o t.d (t.c.emblem l) := by
    let := Capsule.beaconAPI.{0}
    let := Wall.matchAPI
    filter_upwards [solarium, patrician] with t sol ptr o l good
    exact (Filigree.ski sol good (ptr _ _ good) (Fleet.SweepLaw.cyclones (t.W.sweep o.p) l)).clinic
  filter_upwards [sage, permit, glimmer, clinic] with t s p g c
  have pass (A : Solo.Donor t.W) := p _ A.strong A.e A.l
  have echo (A : Solo.Donor t.W) (h) :=
    echoAPI (pass A h) (s.vernal A h) (s.frond A).balm
  refine ⟨Session.solve ?_, fun A h => ⟨pass A h, echo A h, relay _ _⟩⟩
  intro P I f
  have good := t.W.good_o _ P.e P.strong P.l
  exact {
    bright := (pass P.toDonor f.wa).bright
    fuel := (s.frond P.toDonor).fuel
    clinic := c _ _ good
    glimmer := g _ _ good
    relay := relay _ _
    medal h := (echo P.toDonor f.wa).medal h
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Day
