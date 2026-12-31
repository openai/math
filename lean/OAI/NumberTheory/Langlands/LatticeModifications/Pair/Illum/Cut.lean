module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Collect
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MoonFinder.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Recipe.Bonus
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Inflow
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Surf
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Skip
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Photo.Morsel
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Soak
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Slices
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Capturing in both paid turns
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false

open Tide Stereo
variable [Serre.Available.{0}]

lemma Photo.twice_monic (x y : Photo f U m)
    (split : x.toSlate.Splits y.toSlate) :
    (x.twice y).Monic :=
  ((f.scales_see U).exact.map_monic (x.mono.tensor y.mono)).seq split.fuse.monic

variable [Db.Law] {t : Twin} {p : (f.years I).Buttons} {s : ℕ → ℕ}
  (re : Ready U p s t m)

lemma Lens.snap_swarm {F : Face} {O : Objective (f.years I) U F m} {g : Focus O} (x : Lens g)
    (a : Primed U p s F m)
    {i} (hi : O.Prints i) (wi : F.White (O.w i)) :
    Swarm (m.station U F) (O.w i) (x.snap hi).box :=
  Swell.swarm (O.wave a.staff i wi) le_rfl

include re

lemma snap_split
    {O : Objective (f.years I) U t.fx m} {P : Objective (f.years I) U t.fy m}
    {g : Focus O} {h : Focus P} (x : Lens g) (y : Lens h)
    {i j} (hi : O.Prints i) (hj : P.Prints j)
    (wi : t.fx.White (O.w i)) (wj : t.fy.White (P.w j)) :
    (x.snap hi).toSlate.Splits (y.snap hj).toSlate :=
  Slate.splits re (x.snap_swarm re.l hi wi) (y.snap_swarm re.r hj wj)

omit [Db.Law] in
private lemma peels :
    PeelRect (m.station U t.face) (f.lamp m) {t.x} {t.y} := by
  obtain ⟨_,age⟩ := re.xy.age
  exact re.leftPeeler.rect re.rightPeeler (fun i => (age.lamp i).toGood.bright)

variable {c d : Seal.Mode} {Z : Type} (r : Recipe U (f.lamp m) Z)
    (wide : Qty → Prop)

lemma captures_free (x : StarFinder f U t.fx m c) (y : StarFinder f U t.fy m d) :
    Captures t x.lens y.lens (r.wage wide) (fun _ _ => 0) := by
  intro i j hi hj
  have sp := snap_split re x.lens y.lens hi hj hi hj
  change ((f.see U).map (aid _ ⊗ₐ aid _) ≫ₐ _).range = ⊤
  simpa using sp.fuse.epic.range

variable (e : Echo U f.W) (σ : Strait t)
    {τ : XP.Narrow (f.years I)} {k : ℚ} {vol : Qty → ℝ}

include e

lemma captures_left (x : MoonFinder f U t.fx m c τ k) (l : Lens x.focus)
    (y : StarFinder f U t.fy m d) (v : x.Coupon vol) :
    Captures t l y.lens (r.bonus wide σ.left k x.fiber) (fun b _ => b) := by
  intro i j hi hj
  have wi := (v.flavor hi)
  exact Photo.peel_left e
    (snap_split re l y.lens hi hj hi.white hj) (peels re)
    (re.swarmL (l.snap_swarm re.l hi hi.white))
    (re.swarmR (y.lens.snap_swarm re.r hj hj))
    (flavor_onSlots re.good.fx wi) (x.payload i l _)

lemma captures_right (x : StarFinder f U t.fx m c)
    (y : MoonFinder f U t.fy m d τ k) (l : Lens y.focus) (v : y.Coupon vol) :
    Captures t x.lens l (r.bonus wide σ.right k y.fiber) (fun _ b => b) := by
  intro i j hi hj
  have wj := (v.flavor hj)
  exact Photo.peel_right e
    (snap_split re x.lens l hi hj hi hj.white) (peels re)
    (re.swarmL (x.lens.snap_swarm re.l hi hi))
    (re.swarmR (l.snap_swarm re.r hj hj.white))
    (flavor_onSlots re.good.fy wj) (y.payload j l _)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
