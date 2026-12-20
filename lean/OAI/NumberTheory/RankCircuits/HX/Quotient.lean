/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Factor

/-!
# Subobjects and quotients

These are realized by literally changing numerator or denominator,
and inclusion and projection maps come from the identity wire map.

Also vocabulary for viewing a zone as an object.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {X Y Z : C.Obj}

open Obj

namespace Obj.Sub

@[implicit_reducible] def obj (U : X.Sub) : C.Obj where
  wire := X.wire
  num := U.zone
  den := X.den
  le := U.lo

@[implicit_reducible] def quo (U : X.Sub) : C.Obj where
  wire := X.wire
  num := X.num
  den := U.zone
  le := U.hi

@[legal] theorem legal_obj : Legal (@obj G kx C) := by unfold obj; legal
@[legal] theorem legal_quo : Legal (@quo G kx C) := by unfold quo; legal

@[simp] theorem dim_obj (U : X.Sub) : U.obj.dim = U.dim := rfl

@[simp] theorem dim_quo (U : X.Sub) : U.quo.dim = X.dim - U.dim := by
  change X.num.dim - U.zone.dim =
    (X.num.dim - X.den.dim) - (U.zone.dim - X.den.dim)
  simp

theorem desc_inc (U : X.Sub) : Descends U.obj X (Knobs.id _) := by
  apply Descends.mk'
  · intro p hp
    rw [act_id]
    exact U.hi hp
  · intro p hp; rwa [act_id]

theorem desc_proj (U : X.Sub) : Descends X U.quo (Knobs.id _) := by
  apply Descends.mk'
  · intro p hp; rwa [act_id]
  · intro p hp
    rw [act_id]
    exact U.lo hp

def inc (U : X.Sub) : U.obj ⟶ₕ X := U.desc_inc.hom
def proj (U : X.Sub) : X ⟶ₕ U.quo := U.desc_proj.hom
@[legal] theorem legal_inc : Legal (@inc G kx C) := by unfold inc; legal
@[legal] theorem legal_proj : Legal (@proj G kx C) := by unfold proj; legal

variable (U : X.Sub)

@[simp] theorem inc_view (p : C.Pin s U.obj.wire) (h : p ∈ₕ U.obj.num) :
    U.inc (U.obj.view p h) = X.view p (U.hi h) := by
  rw [inc, Descends.hom_view, view_eq, act_id, sub_self]
  exact Zone.zero_mem _

@[simp] theorem proj_view (p : C.Pin s X.wire) (h : p ∈ₕ X.num) :
    U.proj (X.view p h) = U.quo.view p h := by
  rw [proj, Descends.hom_view, view_eq, act_id, sub_self]
  exact Zone.zero_mem _

@[simp] theorem inc_injective : U.inc.Injective := by
  intro s x y
  induction x using El.ind
  induction y using El.ind
  rw [inc_view, inc_view, view_eq, view_eq]
  exact id

@[simp] theorem inc_mem (x : U.obj.El s) : U.inc x ∈ₕ U := by
  induction x using El.ind
  simpa

theorem exists_inc {U : X.Sub} {x : X.El s} (h : x ∈ₕ U) :
    ∃ p, U.inc p = x := by
  obtain ⟨p,hp,rfl⟩ := h
  exact ⟨_, inc_view U p hp⟩


@[simp] theorem inc_range : U.inc.range = U := by
  ext x
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨p,rfl⟩; exact U.inc_mem p, fun h => exists_inc h⟩

@[simp] theorem inc_eq {x y : U.obj.El s} : U.inc x = U.inc y ↔ x = y := U.inc_injective.eq_iff

@[simp] theorem inc_eq_zero {x : U.obj.El s} : U.inc x = 0 ↔ x = 0 :=
  by rw [← U.inc.apply_zero, inc_eq]

@[simp] theorem proj_surjective : U.proj.Surjective := by
  intro s y
  induction y using El.ind with | view p hp => exact ⟨_, proj_view U p hp⟩

@[simp] theorem proj_ker : U.proj.ker = U := by
  ext
  rename_i x
  induction x using El.ind
  rw [Hom.mem_ker,proj_view,view_eq_zero,view_mem]
  rfl

@[simp] theorem proj_eq_zero {x : X.El s} : U.proj x = 0 ↔ x ∈ₕ U := by
  rw [← Hom.mem_ker,U.proj_ker]

theorem proj_eq {x y : X.El s} : U.proj x = U.proj y ↔ x - y ∈ₕ U := by
  rw [← sub_eq_zero, ← Hom.apply_sub, proj_eq_zero]

@[simp] theorem proj_inc (x : U.obj.El s) : U.proj (U.inc x) = 0 := by simp


/-- Bundle an element. -/
def inObj {U : X.Sub} (x : X.El s) (h : x ∈ₕ U) : U.obj.El s :=
  (exists_inc h).choose

@[simp] theorem inc_inObj (x : X.El s) (h : x ∈ₕ U) : U.inc (inObj x h) = x :=
  (exists_inc h).choose_spec

@[legal] theorem legal_inObj :
    Legal (fun (X : C.Obj) (U : X.Sub) (x : X.El s) (h : x ∈ₕ U) => inObj x h) := by
  legal_intro I X hX U hU x hx h hh
  obtain ⟨p,hp,e⟩ := Hom.lift_range (fun i => (U i).inc) x (by simpa)
  have : (fun i => inObj (x i) (h i)) = p :=
    funext fun i => (U i).inc_injective (by rw [inc_inObj,e])
  rw [this]
  exact plot_iff_legal.mpr hp

end Obj.Sub

namespace Hom

/-- Restrict domain. -/
def restrict (f : X ⟶ₕ Y) (U : X.Sub) : U.obj ⟶ₕ Y := f.comp U.inc

/-- Restrict codomain. -/
def corestrict (f : X ⟶ₕ Y) (V : Y.Sub) (h : f.range ≤ V) : X ⟶ₕ V.obj :=
  V.inc.monoLift f V.inc_injective (by simpa)

/-- Restrict domain and codomain. -/
def subMap (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) :
    U.obj ⟶ₕ V.obj :=
  (f.restrict U).corestrict V (by rwa [restrict, range,image_comp,image_top,Sub.inc_range])

def desc (f : X ⟶ₕ Y) (U : X.Sub) (h : U ≤ f.ker) : U.quo ⟶ₕ Y :=
  U.proj.epiDesc f U.proj_surjective (by simpa)

def quoMap (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) (h : f.image U ≤ V) :
    U.quo ⟶ₕ V.quo :=
  (V.proj.comp f).desc U (by
    rw [ker, preimage_comp, preimage_bot,Sub.proj_ker]
    exact image_le.mp h)

@[legal] theorem legal_restrict : Legal (@restrict G kx C) := by unfold restrict; legal
@[legal] theorem legal_corestrict : Legal (@corestrict G kx C) := by unfold corestrict; legal
@[legal] theorem legal_subMap : Legal (@subMap G kx C) := by unfold subMap; legal
@[legal] theorem legal_desc : Legal (@desc G kx C) := by unfold desc; legal
@[legal] theorem legal_quoMap : Legal (@quoMap G kx C) := by unfold quoMap; legal

variable (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub)

@[simp] theorem restrict_apply (x : U.obj.El s) : f.restrict U x = f (U.inc x) := by
  simp [restrict]

@[simp] theorem inc_corestrict (h) (x : X.El s) : V.inc (f.corestrict V h x) = f x := by
  simp [corestrict]

@[simp] theorem inc_subMap (h) (x : U.obj.El s) :
    V.inc (f.subMap U V h x) = f (U.inc x) := by simp [subMap]

@[simp] theorem desc_proj (h) (x : X.El s) : f.desc U h (U.proj x) = f x := by simp [desc]

@[simp] theorem quoMap_proj (h) (x : X.El s) :
    f.quoMap U V h (U.proj x) = V.proj (f x) := by simp [quoMap]

end Hom

namespace Zone

variable {A B : kx.Wire}

@[implicit_reducible] def obj (U : C.Zone A) : C.Obj where
  wire := A
  num := U
  den := ⊥
  le := bot_le

@[legal] theorem legal_obj : Legal (@obj G kx C) := by unfold obj; legal

@[simp] theorem dim_obj (U : C.Zone A) : U.obj.dim = U.dim := by
  change U.dim - (⊥ : C.Zone A).dim = _
  simp

/-- Read out representatives. -/
def val (U : C.Zone A) : U.obj.El s → C.Pin s A :=
  Obj.lift (fun p _ => p) fun _ _ _ _ h => sub_eq_zero.mp (mem_bot.mp h)

@[simp] theorem val_view (U : C.Zone A) (p : C.Pin s A) (h : p ∈ₕ U.obj.num) :
    U.val (U.obj.view p h) = p := rfl

@[legal] theorem legal_val : Legal (@val G kx C s) := by
  legal_intro I A hA U hU x hx
  obtain ⟨p,hp,k,rfl⟩ := Obj.plot_el hx
  simpa only [val_view]

variable (U : C.Zone A)

@[simp] theorem val_mem (x : U.obj.El s) : U.val x ∈ₕ U := by
  induction x using El.ind; simpa

@[simp] theorem view_val (x : U.obj.El s) :
    U.obj.view (U.val x) (U.val_mem x) = x := by induction x using El.ind; rfl

@[simp] theorem val_zero : U.val (0 : U.obj.El s) = 0 := rfl
@[simp] theorem val_add (x y : U.obj.El s) :
    U.val (x+y) = U.val x + U.val y := by
  induction x using El.ind; induction y using El.ind; rfl

@[simp] theorem val_neg (x : U.obj.El s) : U.val (-x) = -U.val x := by
  induction x using El.ind; rfl

@[simp] theorem val_sub (x y : U.obj.El s) :
    U.val (x-y) = U.val x - U.val y := by simp [sub_eq_add_neg]

@[simp] theorem val_inj {x y : U.obj.El s} : U.val x = U.val y ↔ x = y := by
  induction x using El.ind
  induction y using El.ind
  rw [val_view,val_view]
  simp [obj,sub_eq_zero]

theorem desc_map (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V) :
    Descends U.obj V.obj f :=
  ⟨h, by simp [obj]⟩

def map (V : C.Zone B) (f : kx.Arr A B) (h : U.image f ≤ V) : U.obj ⟶ₕ V.obj :=
  (desc_map U V f h).hom

@[legal] theorem legal_map : Legal (@map G kx C) := by unfold map; legal

@[simp] theorem val_map (V : C.Zone B) (f : kx.Arr A B) (h) (x : U.obj.El s) :
    V.val (U.map V f h x) = C.act f (U.val x) := by
  induction x using El.ind
  simp [map]

end Zone
end OAI.NumberTheory.RankCircuits.HX
