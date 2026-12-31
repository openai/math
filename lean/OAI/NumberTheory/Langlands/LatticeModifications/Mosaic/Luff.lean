module

public import OAI.NumberTheory.Langlands.AG.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Breeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Sail

/-!
# Strict and exceptional rigs
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.CategoryTheory AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} {w : List (Step n E)} {X : Space k} {A B : CommAlgCat.{0} k}

namespace Mosaic
open QC Pennon GD

variable [Finite E]
  {Y : Space k} {G : GD X} {f : X ⟶ chain p k w} {a : Mosaic w}
  {K : Type} [Field K] [Algebra k K] [ZeroCast K p] [PerfectRing K p]

variable [Grass.API]

lemma fillsHeading : Fills (a.heading p k) (a.headingOut p k) :=
  fun _ x => a.sail_sheet x

namespace Breeze

variable {u : Y ⟶ a.gyre p k} {g : Y ⟶ X}
  (s : IsPullback u g (a.passage p k) f)
  (b : a.Breeze G f)

/-- The displayed map into unpulled bearings. -/
abbrev display := bridge s ≫ Pennon.pull (a.sextant p k) f

lemma fillsDisplay : Fills (a.heading p k) (display s) := by
  rw [display,bridge_pull]
  exact fillsHeading.comp _

abbrev SteadyRig := Rig b.w.eqc ((a.steady p k).pull (Pennon.pull _ f)) (bridge s)

def stamp (r : SteadyRig s b) : EStamp r.gd :=
  eStamp (M := b.w.eqc) (s := (a.heading p k).pull f) r.map (fillsDisplay s) b.heading

lemma stamp_pull (r : SteadyRig s b) : (stamp s b r).stamp = (a.galeStamp p k).pull u := by
  change (fillsDisplay s).stamp = (fillsHeading.comp u).stamp
  congr 1
  exact bridge_pull s

variable {v : Y ⟶ a.starlight p k} (t : IsPullback v g (a.starboard p k ≫ π _) f)

abbrev ClearRig := Rig b.w.eqc.withOne ((a.clearSky p k).pull (Pennon.pull (a.sky p k) f)) (bridge t)

variable [Zariski X] [PerfectLocal p X] [Zariski G.arr] [PerfectLocal p G.arr]
    [Zariski Y] [PerfectLocal p Y]

def rigSteady : SteadyRig s b :=
  Rig.of_temper (bridge_glass s (a.steady_glass ..)) b.steady

def rigClear : ClearRig b t :=
  Rig.of_temper (bridge_glass t (a.starboard_glass ..)) b.clear

end OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Breeze
