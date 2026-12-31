module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Hostess
import OAI.NumberTheory.Langlands.LatticeModifications.Point.Cool.Gala
import OAI.NumberTheory.Langlands.LatticeModifications.Day.LightClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FleetRank
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.InkClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Close.IceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Anvil.AnvilAhead
import OAI.NumberTheory.Langlands.BT.CAT

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open _root_.Filter

theorem hostess [DayKit] :
    ∀ᶠ t in daytime, ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Hostess l := by
  have := ShellProof.shellAPI
  have := haveTrajectory
  filter_upwards [light] with t service I o l ok
  have mem : ∀ i, (t.W.fleet _).has (o.out i).vox := by
    cases ok
    intro
    exact (t.W.member _ _).has
  have rig := t.W.rigorous o.p
  exact Point.Cool.Gala.hostess (f := _) {
    roof h := (service o l ok).roof h
    mem := mem
    gear := rfl
    rank i := rig.rankLaw (mem i)
    choir i := (rig.consistent (mem i)).choir
    kin := l.kinematics
    det := l.detection
    ahead := FieldSetup.Scope.Quake.Anvil.ahead
    painter := CloseBox.painter rig l
    ice := Rates.Close.icingPlus rig l
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Day
