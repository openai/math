module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Igniter
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen

import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.SideDish
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Slices
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Toss
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.RubyMist
import OAI.NumberTheory.Langlands.LatticeModifications.Oasis.Rampart
import OAI.NumberTheory.Langlands.ArithmeticShtukas.UV.Cook
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Charge

/-!
# Empire assembly

Constructing the Era engine from three main ingredients:

* the gate (warmth, shop and eligibility through
  ordinary epochs, and positive mask algebra),
* master-charge certification (aggregate pledges off the almanac),
* upgrade: Era capacity for the paired width receipt, via the crest.

Uses Cuisine/PIT machinery for the positive mask algebra.
-/

public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oasis

open Stereo Almanac Supply Cuisine Tide PIT Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {G : Foundry B S} {s : G.Shop}
  [GenericKit.{0}] [VelocityKit.{0}] [Serre.Available.{0}]
  {o : Outpost B} {l : S.Scope o.p} {a : S.QuakeShape}
  {I : Type} {U : UFrame I}
  {D : Daylight S} {R : Rig s o l} {x : Slab o l a U} {g : Dial l a} {W : I → ℝ}

namespace Festival
variable (h : Festival R x g W)

include h
omit [VelocityKit]

theorem tools : Tools R x g W := by
  have bright (i) : (R.fire x g W i).Bright := (h.ready.xy.balance i).toGood.bright
  obtain ⟨l,r⟩ := h.peels
  exact ⟨l.rect r bright, l.garnish bright, r.garnish bright⟩

theorem can [OpenWater] [HarborCore] : CanCook R x g W := by
  intro axis σ side sound r ok
  have pr : Primed U (R.button W) (fun _ => S.clock.totalDim) axis x.m := by
    rcases side with rfl|rfl|rfl
    · exact h.ready.xy
    · exact h.ready.l
    · exact h.ready.r
  obtain ⟨_,cal,_⟩ := pr.calories
  have a := pr.aboard
  exact ⟨_,cal,ok.cook pr sound cal <|
    cal.salad a.wealth (HarborCore.reckon a.sail.anchor) fun i => balanced_value (pr.balance i)⟩

theorem freight [Coast] : Hauls (R.career x g W).st (R.fire x g W) g.pair := by
  intro _ _ _ _ _ _ _ _ a b _
  obtain ⟨i,w⟩ := h.ready.xy.punt a b
  obtain ⟨_,cal,_⟩ := h.ready.xy.calories
  exact ⟨i, Current.mono (fun _ => trivial) (fun _ v => cal.tandem v _ _) w⟩

end Festival

variable [OpenWater] [HarborCore] [Coast]

theorem Gate.igniter (gate : Gate D R g) (master : Master o l) :
    Igniter D R g where
  gate := gate
  cement := cement master.shine
  tools lic run := ((gate.opens lic).festival run).tools
  can lic run := ((gate.opens lic).festival run).can
  freight lic run := ((gate.opens lic).festival run).freight

theorem Gate.empire (gate : Gate D R g) (master : Master o l)
    (up : Upgrade D R g) : Empire D R g :=
  have h := gate.igniter master
  h.empire (gate.reign h.engine up master)

end OAI.NumberTheory.Langlands.LatticeModifications.Oasis
