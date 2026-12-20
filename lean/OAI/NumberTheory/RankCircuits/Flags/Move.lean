/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Leakage
public import OAI.NumberTheory.RankCircuits.HX.Iso

/-!
# Moving flags by isomorphisms
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj} (u : V ≃ₕ W) (X Y : V.Flag)

namespace Iso

def cutMap : CutMap V W :=
  ⟨u.image,fun _ _ => u.hom.image_mono,by simp,u.surjective.range,by legal⟩

/-- Move a flag by an isomorphism. For automorphisms also `u • X`.
Use `Flag.smul_eq` to change to this form. -/
def move := u.cutMap.map X

@[legal] theorem legal_cutMap : Legal (@cutMap G κ C) := by unfold cutMap; legal
@[legal] theorem legal_move : Legal (@move G κ C) := by unfold move; legal

@[simp] theorem cut_move (t) : (u.move X).cut t = u.image (X.cut t) := rfl

theorem lift_move (h : W.Sub → G.R) (l : Legal h := by legal) :
    (u.move X).lift h = X.lift (fun a => h (u.image a)) := by
  layer t; rw [cut_move,Flag.cut_zero,Flag.cut_zero]
  split
  · rw [show u.image ⊤ = ⊤ from u.surjective.range]
  · simp

@[simp] theorem move_refl : (refl V).move X = X := by ext1; simp
@[simp] theorem move_trans (v : W ≃ₕ U) : (u.trans v).move X = v.move (u.move X) :=
  by ext1; simp

@[simp] theorem symm_move_move : u.symm.move (u.move X) = X := by rw [← move_trans]; simp
@[simp] theorem move_symm_move (Z) : u.move (u.symm.move Z) = Z := by rw [← move_trans]; simp

theorem move_mono : Monotone u.move := u.cutMap.map_mono

@[simp] theorem move_le_move : u.move X ≤ u.move Y ↔ X ≤ Y :=
  forall_congr' fun _ => u.image_le_image
@[simp] theorem move_inj : u.move X = u.move Y ↔ X = Y := by
  simp only [le_antisymm_iff,move_le_move]
@[simp] theorem move_inf : u.move (X ⊓ Y) = u.move X ⊓ u.move Y := by ext1; simp [image_inf]
@[simp] theorem move_sup : u.move (X ⊔ Y) = u.move X ⊔ u.move Y := by ext1; simp [Hom.image_sup]
@[simp] theorem move_zero : u.move 0 = 0 := u.cutMap.map_zero
@[simp] theorem move_const (a ma) : u.move (V.const a ma) = W.const a ma := u.cutMap.map_const ..
@[simp] theorem move_shift (a ma) : u.move (X.shift a ma) = (u.move X).shift a ma :=
  u.cutMap.map_shift ..
@[simp] theorem move_scale (a ma) : u.move (X.scale a ma) = (u.move X).scale a ma :=
  u.cutMap.map_scale ..
@[simp] theorem tr_move : (u.move X).tr = X.tr := by rw [Flag.tr,u.lift_move X _,Flag.tr]; simp
@[simp] theorem over_move : (u.move X).over (u.move Y) = X.over Y := by layer t; simp
@[simp] theorem d₁_move : (u.move X).d₁ (u.move Y) = X.d₁ Y := by simp [Flag.d₁]

theorem leak_eq_over (Z) : X.leak u.hom Z = (u.move X).over Z := by layer t; rfl

theorem leak_move (f : W ⟶ₕ U) (Z) : (u.move X).leak f Z = X.leak (f.comp u.hom) Z :=
  by layer t; simp [Hom.image_comp]

theorem leak_move_right (f : U ⟶ₕ W) (Z : U.Flag) :
    Z.leak f (u.move X) = Z.leak (u.symm.hom.comp f) X := by
  layer t; rw [← u.symm.leak_image]; simp [Hom.image_comp]

@[simp] theorem move_add : u.move (X+Y) = u.move X + u.move Y := by
  ext1; apply eq_of_forall_ge_iff
  intro a; simp only [cut_move,Hom.image_le,Flag.cut_add_le,← image_inf]

@[simp] theorem move_seg (t) : u.move (X.seg Y t) = (u.move X).seg (u.move Y) t := by
  simp [Flag.seg]

variable (a b : V.Aut)

@[simp] theorem move_one : (1 : V.Aut).move X = X := move_refl X
@[simp] theorem move_mul : (a*b).move X = a.move (b.move X) := move_trans ..
@[simp] theorem move_inv_move : a⁻¹.move (a.move X) = X := symm_move_move ..
@[simp] theorem move_move_inv : a.move (a⁻¹.move X) = X := move_symm_move ..

end Iso

namespace Flag

theorem On.move {X : V.Flag} {s} (h : X.On s) : (u.move X).On s := h.map u.cutMap
theorem Within.move {X : V.Flag} {a b} (h : X.Within a b) : (u.move X).Within a b :=
  h.map u.cutMap

instance : MulAction V.Aut V.Flag where
  smul := Iso.move
  one_smul := Iso.move_one
  mul_smul _ _ _ := Iso.move_mul ..

theorem smul_eq (a : V.Aut) : a • X = a.move X := rfl

@[legal] theorem legal_smul : Legal (fun (V : C.Obj) (a : V.Aut) (X : V.Flag) => a • X) := by legal

end Flag
end OAI.NumberTheory.RankCircuits.HX.Obj
