/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Via

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits

open NSA Growth HX HX.Obj

set_option synthInstance.maxSize 4096

namespace HX.Hom

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X Y Z : C.Obj}
variable {f : X ⟶ₕ Y}

namespace Surjective

def cutMap (e : f.Surjective) : CutMap X Y :=
  ⟨f.image,fun _ _ => f.image_mono,by simp,e.range,by legal⟩

def push (e : f.Surjective) : X.Flag → Y.Flag := e.cutMap.map

@[legal] theorem legal_cutMap : Legal (@cutMap G _ C) := by unfold cutMap; legal
@[legal] theorem legal_push : Legal (@push G _ C) := by unfold push; legal

variable (e : f.Surjective) (F G' : X.Flag) (H : Y.Flag)

@[simp] theorem cut_push (t) : (e.push F).cut t = f.image (F.cut t) := rfl
theorem push_mono : Monotone e.push := e.cutMap.map_mono
theorem push_le : e.push F ≤ H ↔ F.Via f H := Iff.rfl
theorem via_push : F.Via f (e.push F) := (e.push_le ..).mp le_rfl

theorem push_comp {g : Y ⟶ₕ Z} (e' : g.Surjective) :
    (e'.comp e).push F = e'.push (e.push F) := by ext1; simp [image_comp]

@[simp] theorem push_zero : e.push 0 = 0 := e.cutMap.map_zero
@[simp] theorem push_const (a m) : e.push (X.const a m) = Y.const a m := e.cutMap.map_const ..
@[simp] theorem push_shift (a m) : e.push (F.shift a m) = (e.push F).shift a m :=
  e.cutMap.map_shift ..

@[simp] theorem push_scale (a m) : e.push (F.scale a m) = (e.push F).scale a m :=
  e.cutMap.map_scale ..
@[simp] theorem push_sup : e.push (F ⊔ G') = e.push F ⊔ e.push G' := by ext1; simp [image_sup]

theorem push_add_le : e.push (F+G') ≤ e.push F + e.push G' :=
  (e.push_le ..).mpr ((e.via_push F).plus (e.via_push G'))

theorem over_push_eq : (e.push F).over H = F.leak f H := by layer t; rfl
theorem over_push_le : (e.push F).over (e.push G') ≤ F.over G' := by
  layer t
  rw [cut_push,cut_push]
  exact f.leak_image_le ..
theorem d₁_push_le : (e.push F).d₁ (e.push G') ≤ F.d₁ G' :=
  add_le_add (e.over_push_le ..) (e.over_push_le ..)

theorem leak_push {g : Y ⟶ₕ Z} (H : Z.Flag) :
    (e.push F).leak g H = F.leak (g.comp f) H := by layer t; simp [image_comp]

theorem push_iso (u : X ≃ₕ Y) : u.surjective.push F = u.move F := rfl
end Surjective

namespace Injective

def cutMap (i : f.Injective) : CutMap Y X :=
  ⟨f.preimage,fun _ _ => f.preimage_mono,i.ker,by simp,by legal⟩

def pull (i : f.Injective) : Y.Flag → X.Flag := i.cutMap.map

@[legal] theorem legal_cutMap : Legal (@cutMap G _ C) := by unfold cutMap; legal
@[legal] theorem legal_pull : Legal (@pull G _ C) := by unfold pull; legal

variable (i : f.Injective) (F G' : Y.Flag) (H : X.Flag)


@[simp] theorem cut_pull (t) : (i.pull F).cut t = f.preimage (F.cut t) := rfl
theorem pull_mono : Monotone i.pull := i.cutMap.map_mono
theorem le_pull : H ≤ i.pull F ↔ H.Via f F := Flag.via_iff.symm
theorem via_pull : (i.pull F).Via f F := (i.le_pull ..).mp le_rfl

theorem pull_comp {g : Z ⟶ₕ X} (i' : g.Injective) :
    (i.comp i').pull F = i'.pull (i.pull F) := by ext1; simp [preimage_comp]

@[simp] theorem pull_zero : i.pull 0 = 0 := i.cutMap.map_zero
@[simp] theorem pull_const (a m) : i.pull (Y.const a m) = X.const a m := i.cutMap.map_const ..
@[simp] theorem pull_shift (a m) : i.pull (F.shift a m) = (i.pull F).shift a m :=
  i.cutMap.map_shift ..
@[simp] theorem pull_scale (a m) : i.pull (F.scale a m) = (i.pull F).scale a m :=
  i.cutMap.map_scale ..
@[simp] theorem pull_inf : i.pull (F ⊓ G') = i.pull F ⊓ i.pull G' := by ext1; simp [preimage_inf]

theorem le_pull_add : i.pull F + i.pull G' ≤ i.pull (F+G') :=
  (i.le_pull ..).mpr ((i.via_pull F).plus (i.via_pull G'))

theorem over_pull_eq : H.over (i.pull F) = H.leak f F := by layer t; simp [Hom.leak_image]
theorem over_pull_le : (i.pull F).over (i.pull G') ≤ F.over G' := by
  layer t
  rw [cut_pull,cut_pull]
  exact f.leak_preimage_le ..
theorem d₁_pull_le : (i.pull F).d₁ (i.pull G') ≤ F.d₁ G' :=
  add_le_add (i.over_pull_le ..) (i.over_pull_le ..)

theorem leak_pull {g : Z ⟶ₕ X} (H : Z.Flag) :
    H.leak g (i.pull F) = H.leak (f.comp g) F := by
  layer t
  rw [cut_pull, ← Hom.leak_image, image_comp]

theorem pull_iso (u : X ≃ₕ Y) : u.injective.pull F = u.symm.move F := by
  ext1; simp only [cut_pull,Iso.cut_move,u.image_symm]

end Injective
