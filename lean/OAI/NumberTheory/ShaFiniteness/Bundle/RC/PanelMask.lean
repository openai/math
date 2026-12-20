module

public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.PanelBar
public import OAI.NumberTheory.ShaFiniteness.Bundle.RC.Heat

/-!
# Projection as a functor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Panels
open OAI.NumberTheory.RankCircuits NSA Growth HX HX.Obj RC
set_option synthInstance.maxSize 4096

variable {G : Scale} {κ : Sig G} {H : HX G κ}
variable {I : Type} (P : Panels H I) (i : I)
variable {X Y Z : H.Obj}

abbrev part (X : H.Obj) := (P.proj i X).image ⊤
abbrev mask (X : H.Obj) := (P.part i X).obj

theorem mem_part {s} (x : X.El s) : x ∈ₕ P.part i X ↔ P.proj i X x = x := by
  simp only [part,mem_image,Sub.mem_top,true_and]

theorem maps (f : X ⟶ₕ Y) : f.image (P.part i X) ≤ P.part i Y := by
  intro _ y h
  obtain ⟨x,hx,rfl⟩ := Hom.mem_image.mp h
  rw [mem_part, P.natural_apply, (P.mem_part i x).mp hx]

def map (f : X ⟶ₕ Y) : P.mask i X ⟶ₕ P.mask i Y := f.subMap _ _ (P.maps i f)

abbrev inc (X : H.Obj) := (P.part i X).inc

theorem inc_map {s} (f : X ⟶ₕ Y) (x : (P.mask i X).El s) :
    P.inc i Y (P.map i f x) = f (P.inc i X x) := by
  exact Hom.inc_subMap ..

theorem map_id : P.map i (Hom.id X) = Hom.id (P.mask i X) := by
  ext
  apply (P.part i X).inc_injective
  rw [P.inc_map,Hom.id_apply,Hom.id_apply]

theorem map_add (f g : X ⟶ₕ Y) : P.map i (f+g) = P.map i f + P.map i g := by
  ext
  apply (P.part i Y).inc_injective
  rw [P.inc_map,Hom.add_apply,Hom.add_apply,Hom.apply_add,P.inc_map,P.inc_map]

theorem map_comp (g : Y ⟶ₕ Z) (f : X ⟶ₕ Y) :
    P.map i (g.comp f) = (P.map i g).comp (P.map i f) := by
  ext
  apply (P.part i Z).inc_injective
  rw [P.inc_map,Hom.comp_apply,Hom.comp_apply,P.inc_map,P.inc_map]

theorem map_proj : P.map i (P.proj i X) = Hom.id (P.mask i X) := by
  ext
  apply (P.part i X).inc_injective
  rw [P.inc_map,Hom.id_apply]
  exact (P.mem_part i _).mp (Sub.inc_mem ..)

def shade (U : X.Sub) : (P.mask i X).Sub := (P.inc i X).preimage U

theorem inc_shade (U : X.Sub) :
    (P.inc i X).image (P.shade i U) = (P.proj i X).image U := by
  rw [shade,Hom.image_preimage,inc,Sub.inc_range]
  ext
  simp only [Sub.mem_inf, Sub.mem_top, mem_image]
  tauto

private theorem inj_image : Function.Injective (P.inc i X).image :=
  Function.LeftInverse.injective (g:=(P.inc i X).preimage)
    (P.part i X).inc_injective.preimage_image

theorem shade_inf (U V : X.Sub) :
    P.shade i (U ⊓ V) = P.shade i U ⊓ P.shade i V := Hom.preimage_inf ..

theorem shade_top : P.shade i (⊤ : X.Sub) = ⊤ :=
  (P.inc i X).preimage_top

theorem shade_sup (U V : X.Sub) :
    P.shade i (U ⊔ V) = P.shade i U ⊔ P.shade i V := by
  apply P.inj_image i
  simp only [Hom.image_sup,inc_shade]

theorem shade_preimage (f : X ⟶ₕ Y) (V : Y.Sub) :
    P.shade i (f.preimage V) = (P.map i f).preimage (P.shade i V) := by
  ext
  erw [shade,shade,Hom.mem_preimage, Hom.mem_preimage,Hom.mem_preimage,Hom.mem_preimage,inc_map]

theorem shade_image (f : X ⟶ₕ Y) (U : X.Sub) :
    P.shade i (f.image U) = (P.map i f).image (P.shade i U) := by
  apply P.inj_image i
  have e : (P.inc i Y).comp (P.map i f) = f.comp (P.inc i X) := by
    ext x
    exact (Hom.comp_apply (P.inc i Y) (P.map i f) x).trans <|
      (P.inc_map i f x).trans (Hom.comp_apply f (P.inc i X) x).symm
  rw [inc_shade, ← Hom.image_comp,P.natural, ← Hom.image_comp, e, Hom.image_comp,
    Hom.image_comp,inc_shade]

theorem leak_shade (U V : X.Sub) :
    (P.shade i U).leak (P.shade i V) =
      ((P.proj i X).image U).leak ((P.proj i X).image V) := by
  rw [← P.inc_shade, ← P.inc_shade]
  exact ((P.part i X).inc_injective.leak_image ..).symm

variable [H.Rolls]

theorem shade_roll (U : X.Sub) (d : G.R) :
    P.shade i (U.roll d) = (P.shade i U).roll d := by
  apply P.inj_image i
  simp only [Hom.image_roll,inc_shade]

theorem brief_shade {U : X.Sub} (k : Brief U) : Brief (P.shade i U) :=
  k.preimage _

theorem bar_mask {B : G.R} (b : 0 < B) (h : Bar B X) :
    Bar B (P.mask i X) := by
  obtain ⟨m,hf,hb⟩ := h
  have k : (P.part i X).Free B ((P.part i X).dim / B) :=
    P.free_image i hf (by rw [mul_div_cancel₀ _ b.ne'])
  refine ⟨_, Sub.free_obj.mpr k,?_⟩
  have le : (P.part i X).dim / B ≤ m := by
    rw [div_le_iff₀ b,mul_comm, ← hf.dim]
    exact Sub.dim_le _
  trop only [k.mass_nonneg b,hb,le]

end OAI.NumberTheory.ShaFiniteness.Panels
