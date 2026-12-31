module

public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.FerryLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Morning
public import OAI.NumberTheory.Langlands.LatticeModifications.Palace.Excellent
import OAI.NumberTheory.Langlands.LatticeModifications.Palace.HumPoster
import OAI.NumberTheory.Langlands.LatticeModifications.Couture.RankDress.OcarinaRank
import OAI.NumberTheory.Langlands.Active.Plucks.Pluck

/-!
# Actor credentials
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Solo

open ArithmeticIntersections Arith Supply Emission Couture _root_.Filter
open Rush _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Pair Illum DG

set_option backward.isDefEq.lazyProjDelta false

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}]
  [Reamp.{0}]
  {W : Palace S}


omit [Reamp] in
theorem Donor.hymn [VelocityKit.{0}] [W.Excellent] (D : Donor W) (pol : D.act.Polished) (w : ℝ) :
    ((D.film pol).year w).Hum (.id W.B.R.N.op) := by
  refine W.hum_poster D.p D.e w ?_
  have h := (W.fit D.p D.e).aligned
  rw [W.rank_eq] at h
  exact h

variable [Morning W] (P : Pulp W)

theorem Pulp.sings : P.seat.year.Hum (.id W.B.R.N.op) := by
  let d := P.seat.dress
  have g := Morning.dawn P
  refine ⟨fun x => (d.expand_rank x).trans (g.len x),?_⟩
  have h : d.console.w.A.Plucks d.m.wire.contract d.center.A :=
    fun {_ _} f z => d.console.w.pull_wr _ f z
  exact h.restrictRote (r := d.m.wire.expand) g.rote

end OAI.NumberTheory.Langlands.LatticeModifications.Solo
