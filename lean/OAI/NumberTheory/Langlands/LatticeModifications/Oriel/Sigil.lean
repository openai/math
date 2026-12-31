module

public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Iris
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Monocle.Rebate
public import OAI.NumberTheory.Langlands.LatticeModifications.Oriel.Transverse

/-! # Sigils at stamped packets -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Oriel

open _root_.CategoryTheory DG Lab Probe _root_.Filter

open Supply PIT Emission XP
open scoped Ac


variable [Serre.Available.{0}] {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T}
  {t : Narrow x} {U : UFrame I} {F : Face} {a : ℚ} {m : T.Records}

-- Station composites.
set_option backward.isDefEq.lazyProjDelta false

section

variable (t U F a m)

abbrev knot := (t.bill U F a m).test.Packet

abbrev badge (u : (t.scene U F a m).seed.Obj) (p : knot t U F a m) :=
  (t.bill U F a m).plate u p.val

abbrev ValidBadge (u : (t.scene U F a m).seed.Obj) (p : knot t U F a m) :=
  Monocle.Val U F a m (badge t U F a m u p)

end

variable {z : Seal.Mode} (v : Monocle t U F a m)
  {Y : Mint (bare x U F m).studio.heart}
  (S : (t.bill U F a m).studio.Sightline (wedge F a).cone z (v.mint Y))

abbrev sigil {u} {p} (h : ValidBadge t U F a m u p) :=
  frameMark v S u p h.live h

variable (w : (x.scene U F m).seed.Obj) {y : ℚ} (hy : 0 ≤ y)
  (p : knot t U F a m)
  (h : ValidBadge t U F a m (atYaw t U F a m w y) p)
  (k : ValidBadge t U F a m ((t.entrance U F a m).obj w) p)
  (zero : (badge t U F a m ((t.entrance U F a m).obj w) p).tag.yaw = 0)

include zero

lemma ease_stamp :
    v.see.map ((t.bill U F a m).roll.stroke (ease t U F a m w hy) p) ≫ₐ v.ι k = v.ι h :=
  v.rebate_stamp (t.bill U F a m).stamp.batch ((bare x U F m).grove.grain w.1) p.val.box
    h k zero

lemma ease_sigil :
    ((t.bill U F a m).studio.seen (wedge F a).cone z (v.mint Y) p).map
      (((t.scene U F a m).gen z).map (ease t U F a m w hy)) ≫ sigil v S k = sigil v S h := by
  have n := S.naturality (ease t U F a m w hy) p h.live k.live
  refine (Category.assoc ..).symm.trans ((congrArg (· ≫ _) n).trans ?_)
  erw [Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  exact (Y.up.map_comp _ _).symm.trans (congrArg _ (ease_stamp v w hy p h k zero))

omit zero

variable {u : (t.scene U F a m).seed.Obj} (g : ValidBadge t U F a m u p)

lemma sigil_same :
    Same (sigil v S g) (Y.up.map (v.ι g)) :=
  ⟨Studio.Sightline.iso S _ p g.live, rfl⟩

lemma sigil_green {c : ℝ} (b : Y.Good c) :
    Green Y.metal (sigil v S g) := by
  refine Green.transfer (Iso.refl _) ?_ (green_up b (v.monic g))
  rw [Iso.refl_hom, Category.comp_id]
  exact sigil_same ..

lemma sigil_cut (yaw : (badge t U F a m u p).tag.yaw = y)
    {r : Receipts (x.machine m) (badge t U F a m u p).box} (b : r.Valid U) :
    Same (sigil v S g) (Y.up.map (cut t U F a m y (v.ok g) r).incl) :=
  (sigil_same ..).trans (same_up _ (v.monic g) (Sb.incl_monic _)
    ((v.range g yaw b).trans (Sb.range_incl _).symm))

def sigil_top (yaw : (badge t U F a m u p).tag.yaw = 0) :=
  Studio.Sightline.iso S u p g.live ≪≫
    Y.up.mapIso (faceIso (v.whole g yaw).iso)

lemma sigil_top_hom (yaw : (badge t U F a m u p).tag.yaw = 0) :
    (sigil_top v S p g yaw).hom = sigil v S g := rfl


set_option backward.isDefEq.respectTransparency.types false in
include S zero h k in
lemma green_ease {c : ℝ} (b : Y.Good c) :
    Green Y.metal (((t.bill U F a m).studio.seen (wedge F a).cone z (v.mint Y) p).map
      (((t.scene U F a m).gen z).map (ease t U F a m w hy))) := by
  refine Green.transfer (sigil_top v S p k zero) ?_ (sigil_green v S p h b)
  erw [sigil_top_hom,ease_sigil v S w hy p h k zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Oriel
