module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Pilot
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Level
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bracket
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.ULPlan.Complete

/-! # Turning perspectives into movies -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}] [Db.Law]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {O : Objective (f.years I) U F m}


omit [Serre.Available] [Db.Law] in
lemma shift (C : DGCat.{0}) [Stable C] : LinearShift C.triCat :=
  fun j => ⟨acFunctor (C.shiftF j).h,fun z => (C.shift z j).tri_iso.map acIso⟩

theorem Perspective.movie [InvitationLaw] [Law.Calc] [Law.PortCriterion]
    [CanvasLaw] [CastLaw] [ScreenLaw] [U.CI]
    {g : Focus O} (s : Perspective g)
    {d} (v : O.fol.bill.Production O.L d) (o : O.fol.Open) : Cinematic g := by
  let : O.fol.U.CI := ‹U.CI›
  exact {
    s with
    lively := excited v
    mount e := (canShoot g v o s.sharp e).map fun k => k.mount s k.level
    plays k _ h r :=
      let ⟨_,_,t⟩ := s.rooms h r
      (k.setup r h).plays t (shift _)
  }

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
