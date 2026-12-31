module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Temperate
public import OAI.NumberTheory.Langlands.LatticeModifications.Arcade
public import OAI.NumberTheory.Langlands.LatticeModifications.Daylight.Beaming.Dip
public import OAI.NumberTheory.Langlands.LatticeModifications.Patrician
public import OAI.NumberTheory.Langlands.LatticeModifications.Emblem
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Advert
public import OAI.NumberTheory.Langlands.LatticeModifications.PostageX
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Dividend
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.LatticeModifications.Ripple
import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Rotunda
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.EstateClosure
import OAI.NumberTheory.Langlands.LatticeModifications.BoxesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseBox.SeedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.AxisClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Day.Perennial
import OAI.NumberTheory.Langlands.LatticeModifications.Day.AtriumDay
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.BathClosure

/-! Beaming days, beacon brightness. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Day

open _root_.Filter
open scoped AG.Concrete Concrete

variable [DayKit]

theorem beaming : ∀ᶠ t in daytime, t.d.Beaming t.c := by
  rw [eventually_iff]
  filter_upwards [Closure.fountain] with r f F _ _ S W _ hd
  exact Census.Fountain.beaming (S := S) (c := r.citrus) (f _ r.flowsInto_citrus) hd.ne'

theorem radiant : ∀ᶠ t in daytime, ∃ D ≥ t.d, D.Beaming t.c ∧ D.Level := by
  rw [eventually_iff]
  filter_upwards [Closure.fountain] with r f F _ _ S W _ hd
  obtain ⟨D,h,beam⟩ := Ripple.rise hd.ne' (f _ r.flowsInto_citrus)
  have b := beam D (fun {_} _ {_} _ _ => le_rfl)
  filter_upwards [eventually_le_atBot D] with d e using ⟨D,e,b,h⟩

theorem arcades :
    ∀ᶠ t in daytime, ∀ D : Daylight t.S, D.Beaming t.c →
      ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Bright l D ∧ o.Patrician (t.c.emblem l) ∧
        ((t.W.fleet o.p).Dividend FieldSetup.Scope.Quake.InSeason (t.c.emblem l) →
          o.Light l D) := by
  have := haveTrajectory
  have := ShellProof.shellAPI
  filter_upwards [ecology, census_basic] with t e base D beam I o l g
  have := Wall.Bunker.estateAPI l.ground
  have rig := t.W.rigorous o.p
  have aux (x : Outpost t.W.bg) (h : t.W.active x) : x.sys.Attained := by
    obtain ⟨p,e⟩ := h
    exact (t.W.stored p e).attained
  have haveAttained (i) : (o.out i).sys.Attained := aux _ (g.good i).2
  exact Atrium.bright (fun i => (g.good i).2) beam base
    (e.winter _ g.strong l).awake FieldSetup.Scope.Quake.axisAPI
    ⟨_,rig.boxLaw (t.W.sweep _)⟩ (CloseBox.flaps rig l) (t.W.strongMass _)

theorem arcade_beaming :
    ∀ᶠ t in daytime, ∀ D : Daylight t.S, D.Beaming t.c →
      ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Bright l D := by
  filter_upwards [arcades] with t a D b I o l g
  exact (a D b o l g).1

theorem arcade :
    ∀ᶠ t in daytime, ∀ {I} (o : Point.Beacon t.W.bg I) (l : t.S.Scope o.p),
      t.W.Green o l → o.Bright l t.d := by
  filter_upwards [arcade_beaming, beaming] with t a b I using a _ b

theorem patrician :
    ∀ᶠ t in daytime, ∀ o l, t.W.good o l → o.Patrician (t.c.emblem l) := by
  filter_upwards [arcades, beaming] with t a b o l g
  exact Outpost.patrician_const_iff.mp (fun I => (a _ b _ _ (g.green I)).2.1)

end OAI.NumberTheory.Langlands.LatticeModifications.Day
