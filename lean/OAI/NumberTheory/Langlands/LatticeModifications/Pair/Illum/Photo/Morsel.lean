module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Echo

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Photo.Slide
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Exposure
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Garnish
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.GalleryWash
import OAI.NumberTheory.Langlands.ULPlan.TotalSub
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Peeling photos in an annual fusion
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open Emission Supply PIT Cuisine DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} {f : Starlight} {U : UFrame I} {m : f.records I}


set_option autoImplicit false
namespace Photo
variable [Serre.Available.{0}]
  (e : Echo U f.W) (x y : Photo f U m)

lemma to_side_eqn {P : Sb x.full} (h : P = x.ι.range) :
    (f.see U).sub P = x.solo.hom.pull x.once.range := by
  rw [h, (f.scales_see U).exact.sub_range, once, Mor.range_seq,
    x.solo.hom_monic.pull_push]

lemma twiceRange :
    (x.twice y).range = (x.fuse y.toSlate).push ((f.see U).sub (x.ι ⊗ₐ y.ι).range) := by
  rw [twice, Mor.range_seq, (f.scales_see U).exact.sub_range]

variable {x y} {H : Face} {S T : Finset ℕ}
  (split : x.toSlate.Splits y.toSlate)
  (rect : PeelRect (m.station U H) (f.lamp m) S T)
  (wx : Swarm ((m.station U H).onSlots S) x.w x.box)
  (wy : Swarm ((m.station U H).onSlots T) y.w y.box)
  {r t : Portion U (f.lamp m)} {u v : ℝ}

include e split rect wx wy in
lemma peel_sup (fr : Flavor ((m.station U H).onSlots S) r x.w u)
    (ft : Flavor ((m.station U H).onSlots T) t y.w v)
    {P : Sb x.full} {Q : Sb y.full}
    (xp : (f.see U).sub P = x.solo.hom.pull (r x.w x.box))
    (yp : (f.see U).sub Q = y.solo.hom.pull (t y.w y.box)) :
    (x.fuse y.toSlate).push
       ((f.see U).sub ((tRight y.full).sub P ⊔ (tLeft x.full).sub Q)) =
     r.peel S (x.w+y.w) (x.box.mul y.box) ⊔ t.peel T (x.w+y.w) (x.box.mul y.box) := by
  obtain ⟨X,ex⟩ := (plank U (f.lamp m)).totalSub_surjective _ (r x.w x.box)
  obtain ⟨Y,ey⟩ := (plank U (f.lamp m)).totalSub_surjective _ (t y.w y.box)
  rw [← ex] at xp
  rw [← ey] at yp
  rw [fuse_rect e split xp yp, split.fuse.epic.push_pull]
  exact rect wx wy X Y _ _ fr ft ex ey

private abbrev blank : Portion U (f.lamp m) := fun _ _ => ⊥

private lemma zeroes {w} :
    Flavor ((m.station U H).onSlots S) (blank (m:=m)) w 0 where
  length _ := by simp [blank]
  sends _ _ _ := by simp [blank]

private lemma null :
    (f.see U).sub (⊥ : Sb x.full) = x.solo.hom.pull (blank x.w x.box) := by
  simp [blank,x.solo.hom_monic.ker]


private lemma blank_peel :
    blank.peel S (x.w+y.w) (x.box.mul y.box) = (⊥ : Sb (meal U (f.lamp m) _)) := by
  simp [Portion.peel, blank]

include e split rect wx wy

lemma peel_left (fr : Flavor ((m.station U H).onSlots S) r x.w u)
    (xp : x.once.range = r x.w x.box) :
    (x.twice y.uncover).range = r.peel S (x.w+y.w) (x.box.mul y.box) := by
  rw [twiceRange]
  have h := peel_sup e split rect wx wy fr zeroes (xp ▸ x.to_side_eqn rfl) null
  erw [AF.sub_bot,sup_bot_eq, AF.sub_range_of_monic _ x.mono, blank_peel,sup_bot_eq] at h
  exact h

lemma peel_right (fr : Flavor ((m.station U H).onSlots T) r y.w u)
    (yp : y.once.range = r y.w y.box) :
    (x.uncover.twice y).range = r.peel T (x.w+y.w) (x.box.mul y.box) := by
  rw [twiceRange]
  have h := peel_sup e split rect wx wy zeroes fr null (yp ▸ y.to_side_eqn rfl)
  erw [AF.sub_bot,bot_sup_eq, AF.sub_range_of_monic _ y.mono, blank_peel,bot_sup_eq] at h
  exact h

end Photo
end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
