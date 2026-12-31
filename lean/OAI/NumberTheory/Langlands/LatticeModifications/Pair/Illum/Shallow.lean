module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.IllumSwim

/-! # Swimming by peer edges -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


open DG
variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
variable {f : Starlight} {F : Face} {m : f.records I}
variable {c : Seal.Mode}
local notation "X" => f.bare U F m c

open Cuisine Cuisine.Tide

open _root_.CategoryTheory
namespace Objective.Scope.Eye
variable (i j : (f.bare U F m c).all.Eye)

lemma swims {p s d} (age : (f.years I).Age U p s d F m) :
    Swarm (M := f.press m) (m.station U F) i.w i.batch := by
  let B := (X).fol.bill
  have p := B.panAll_placed age.setup age.setup.stamp
  have t := p.valuable age.setup B.edict.rulerAll_runs.accepts age.aboard.pad age.basic.heading
    (x := (X).root) (t := i.p) i.live
  have u := t.swarm
  change Swarm (M := f.press m) _ (0 + 0 + i.w) i.batch at u
  simpa only [zero_add] using! u

abbrev stroke (d : i.p ⟶ j.p) : Tape (f.press m) i.batch j.batch :=
  fun e => ((X).fol.ray (X).root d).val e ()

lemma edge (d : i.p ⟶ j.p) :
    mealMap _ (f.lamp m) (i.stroke j d) = peerEdge i j d := rfl


end Objective.Scope.Eye

lemma easyPool {p s d} (age : (f.years I).Age U p s d F m) : Pool False f U F m c := by
  intro i j w δ h
  induction h with
  | @edge i j _ hi hj e =>
    obtain ⟨d,_,k⟩ := e
    exact Route.edge (hi ▸ i.swims age) (hj ▸ j.swims age)
      ⟨_,(i.edge j d).trans k.symm,False.elim⟩
  | symm _ h => exact Route.symm h
  | trans _ _ h t => exact Route.trans h t

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
