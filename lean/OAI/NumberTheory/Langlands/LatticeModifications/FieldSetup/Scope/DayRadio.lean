module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Drift
public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn

/-! # Daylight stabilizer -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Topology.Langlands

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {a : S.QuakeShape}
  (l : S.Scope p)

lemma dayK_eq (x : l.RootDay a) :
    l.dayK x = l.ground.radioStab (l.field.station x) := by
  ext j
  have e := Wall.FieldOver.station_eq (F := l.field) (x := x) (y := l.field.shift _ j x)
  erw [l.field.station_shift] at e
  exact e.symm.trans eq_comm

lemma dayK_radio {h : Neutral l.perm (a.profile false).word}
    (y : (a.one false h).Coast) :
    l.dayK (Drift.radio y) = Drift.stab y := by
  erw [dayK_eq]
  unfold Drift.radio
  rw [l.field.station_radio]
  rfl

lemma dayK_isCO (x : l.RootDay a) : IsCO (l.dayK x) := by
  rw [dayK_eq]
  exact l.ground.radioStab_isCO _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

