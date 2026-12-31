module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Plate.LanderPlate
public import OAI.NumberTheory.Langlands.LatticeModifications.Stereo.Career.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Well

/-!
# Actual installation at a set of stereo senses

Equipment for the actual-era Oasis interface.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] {o : Outpost B}
  {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}

structure Rig (s : G.Shop) (o : Outpost B) (l : S.Scope o.p) where
  tailor : Tailor o.sys
  win : Lander.Window tailor.a
  ask {y} : Terrain l y → (B.script S o.sys).Request
  film (r : (B.script S o.sys).Record) (W : ℝ) (A : Tokens) (X : B.N.op) :
    (⟨tailor,win.view W,r,A,X⟩ : Sight s o.sys).Film W

abbrev Slab (o : Outpost B) (l : S.Scope o.p) (a : S.QuakeShape) (U : UFrame I) :=
  Well l a U (B.script S o.sys)

namespace Rig
variable (R : Rig s o l)

abbrev actor := R.tailor.actor s
abbrev plate : Lander.Plate l G.costumer (B.script S o.sys) :=
  ⟨R.actor,R.win,R.ask⟩

abbrev button := R.plate.buttons (I := I)

abbrev sight (r : (B.script S o.sys).Record) (W : ℝ) (A : Tokens) (X : B.N.op) :
    Sight s o.sys :=
  ⟨R.tailor,R.win.view W,r,A,X⟩

abbrev crew (x : Slab o l a U) (f : Face) (W : I → ℝ) :
    Career s U (fun _ => o.sys) :=
  ⟨fun i => ⟨R.tailor,R.win.view (W i)⟩,x.m,f⟩

abbrev showFilm (x : Slab o l a U) (f : Face) (W : I → ℝ) :
    (R.crew x f W).Film W :=
  fun i => R.film (x.m i) (W i)

abbrev career (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) :=
  R.crew x g.pair.face W

abbrev movies (x : Slab o l a U) (g : Dial l a) (W : I → ℝ) :
    (R.career x g W).Film W :=
  R.showFilm x g.pair.face W

abbrev Exposes : Prop :=
  ∀ r W A X, 1 ≤ W → (R.film r W A X).Exposed

end Rig

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
