module

public import OAI.NumberTheory.Langlands.LatticeModifications.GhostAction
public import OAI.NumberTheory.Langlands.AG.PerfectionLocal
public import OAI.NumberTheory.Langlands.AG.SheafBasic

/-! # Perfection of lattice spaces -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p]
    [PerfectRing k p] {n : ℕ} {E : Type}

instance : PerfectLocal p (lat p k n) :=
  inferInstanceAs (PerfectLocal p (Lat.onPerfect p k n).space)

instance : IsPerfect p (lat p k n) := PerfectLocal.isPerfect p

instance : PerfectLocal p (ghostGauge p k n E) :=
  inferInstanceAs (PerfectLocal p (ghostGauge.onPerfect p k n E).space)

instance : IsPerfect p (ghostGauge p k n E) := PerfectLocal.isPerfect p

instance [Finite E] : IsPerfect p (latSpace p k n E) :=
  PerfectLocal.isPerfect p

end OAI.NumberTheory.Langlands.LatticeModifications
