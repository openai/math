module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heating.Vessel

/-!
# Window on a bar

Use the image in the quotient at depth β of the suffix at α.
When populated by rolling through α, it reads the prefix of
depth β−α. No assumption α≤β is necessary: the window can vanish.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.RC.Heating
open OAI.NumberTheory.RankCircuits NSA Growth HX
open OAI.NumberTheory.HeckeWeil.AR Stage
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ} [H.Rolls]
variable {X Y Z : H.Obj} {B : G.R} {D : Stage} {M : D.Motion}
variable {a b c d : ℝ}

structure Window (X : H.Obj) where
  a : G.R
  b : G.R

namespace Window

open HX.Obj

variable (w : Window X) (z : Window Y) {o : Obs G}

def p : X ⟶ₕ (X.rollIm w.b).quo := (X.rollIm w.b).proj

def room := w.p.image (X.rollIm w.a)

abbrev cell := w.room.obj

def put (x : X.El o) : w.cell.El o :=
  HX.Obj.Sub.inObj (w.p (x.roll w.a)) (w.p.mem_image_of_mem (roll_mem_rollIm ..))

theorem inc_put (x : X.El o) :
    w.room.inc (w.put x) = w.p (x.roll w.a) :=
  HX.Obj.Sub.inc_inObj ..

def entrance : X.El o →+ w.cell.El o where
  toFun := w.put
  map_zero' := by
    apply w.room.inc_injective
    simp [inc_put]
  map_add' := by
    intro x y
    apply w.room.inc_injective
    simp [inc_put]

theorem onto (y : w.cell.El o) : ∃ x, w.put x = y := by
  obtain ⟨x, hx, e⟩ := Hom.mem_image.mp (w.room.inc_mem y)
  obtain ⟨x, rfl⟩ := mem_rollIm.mp hx
  exact ⟨x, w.room.inc_injective ((w.inc_put x).trans e)⟩

def den := (X.rollIm w.b).back w.a

theorem put_zero (x : X.El o) : w.put x = 0 ↔ x ∈ₕ w.den := by
  rw [← w.room.inc_eq_zero, w.inc_put, p, HX.Obj.Sub.proj_eq_zero, den, HX.Obj.Sub.mem_back]

def push (U : X.Sub) : w.cell.Sub :=
  w.room.inc.preimage (w.p.image (U.roll w.a))

def pull (V : w.cell.Sub) : X.Sub :=
  (w.p.preimage (w.room.inc.image V)).back w.a

theorem mem_push {U : X.Sub} (y : w.cell.El o) :
    y ∈ₕ w.push U ↔ ∃ x ∈ₕ U, w.put x = y := by
  rw [push, Hom.mem_preimage, Hom.mem_image]
  constructor
  · rintro ⟨x, hx, e⟩
    obtain ⟨x, hx', rfl⟩ := HX.Obj.Sub.mem_roll.mp hx
    exact ⟨x, hx', w.room.inc_injective ((w.inc_put x).trans e)⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, U.roll_mem_roll w.a hx, (w.inc_put x).symm⟩

theorem mem_pull {V : w.cell.Sub} (x : X.El o) :
    x ∈ₕ w.pull V ↔ w.put x ∈ₕ V := by
  rw [pull, HX.Obj.Sub.mem_back, Hom.mem_preimage, Hom.mem_image, ← w.inc_put]
  simp

theorem push_pull (V : w.cell.Sub) : w.push (w.pull V) = V := by
  ext y
  rw [mem_push]
  obtain ⟨x, rfl⟩ := w.onto y
  simp_rw [w.mem_pull]
  exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun h => ⟨x, h, rfl⟩⟩

theorem push_dim (U : X.Sub) : (w.push U).dim = U.leak w.den := by
  have le : w.p.image (U.roll w.a) ≤ w.room := w.p.image_mono (U.roll_le_rollIm w.a)
  rw [push, ← w.room.inc_injective.dim_image, Hom.image_preimage, w.room.inc_range,
    inf_eq_right.mpr le, ← HX.Obj.Sub.leak_bot, Hom.leak_image, Hom.preimage_bot, p,
    HX.Obj.Sub.proj_ker, HX.Obj.Sub.leak_roll, den]

theorem cell_dim : w.cell.dim = (⊤ : X.Sub).leak w.den := by
  have : w.push ⊤ = ⊤ := by
    ext y; simp [w.mem_push, w.onto]
  rw [← w.push_dim, this, HX.Obj.Sub.dim_top]

theorem trim (f : X ⟶ₕ Y) (ha : z.a ≤ w.a) (hb : z.b ≤ w.b) (hz : 0 ≤ z.a) :
    ∃ g : w.cell ⟶ₕ z.cell, ∀ {s} (x : X.El s),
      g (w.put x) = z.put ((f x).roll (w.a-z.a)) := by
  have le : f.image (X.rollIm w.b) ≤ Y.rollIm z.b := by
    rw [f.image_rollIm]
    exact (f.range.roll_le_rollIm _).trans (Y.rollIm_anti hb)
  let f' := f.quoMap _ _ le
  have diag {s} (x : X.El s) :
      f' (w.room.inc (w.put x)) = z.room.inc (z.put ((f x).roll (w.a-z.a))) := by
    rw [w.inc_put, z.inc_put, p, p, f.quoMap_proj, Hom.apply_roll,
      El.roll_roll _ (sub_nonneg.mpr ha) hz, sub_add_cancel]
  have le' : f'.image w.room ≤ z.room := by
    intro s y hy
    obtain ⟨x, hx, rfl⟩ := Hom.mem_image.mp hy
    obtain ⟨x, rfl⟩ := HX.Obj.Sub.exists_inc hx
    obtain ⟨x, rfl⟩ := w.onto x
    rw [diag]
    exact z.room.inc_mem _
  refine ⟨f'.subMap _ _ le', fun {s} x => z.room.inc_injective ?_⟩
  rw [Hom.inc_subMap, diag]

end OAI.NumberTheory.ShaFiniteness.RC.Heating.Window
