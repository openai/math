module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Exact

/-! Subobjects and intervals. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}

namespace Cut
variable (U : X.Cut)

def incl : U.sub ⟶ₒ X := ⟨_, IsHom.wire (C.wincl _ _ U.adm)⟩

theorem incl_apply (x : U.sub) : U.incl x = x.1 := rfl

@[simp] theorem incl_mk (x : X) (hx : x ∈ U) : U.incl ⟨x,hx⟩ = x := rfl

@[simp] theorem incl_mem (x : U.sub) : U.incl x ∈ U := x.2

theorem incl_injective : Function.Injective U.incl := Subtype.val_injective

@[simp] theorem range_incl : U.incl.range = U := by
  ext x
  rw [Hom.mem_range]
  exact ⟨by rintro ⟨y,rfl⟩; exact y.2, fun h => ⟨⟨x,h⟩,rfl⟩⟩

@[simp] theorem ker_incl : U.incl.ker = ⊥ := Hom.ker_eq_bot.mpr U.incl_injective

@[simp] theorem len_incl_map (V : U.sub.Cut) : len (U.incl.map V) = len V :=
  Hom.len_map_of_injective U.incl_injective V

@[simp] theorem vol_sub : U.sub.vol = len U := by simpa using (U.len_incl_map ⊤).symm

def proj : X ⟶ₒ U.quot := ⟨_, IsHom.wire (C.wproj _ _ U.adm)⟩

theorem proj_surjective : Function.Surjective U.proj :=
  QuotientAddGroup.mk'_surjective _

@[simp] theorem proj_eq_zero (x : X) : U.proj x = 0 ↔ x ∈ U :=
  QuotientAddGroup.eq_zero_iff _


theorem proj_eq_proj (x y : X) : U.proj x = U.proj y ↔ x-y ∈ U := by
  rw [← sub_eq_zero, ← map_sub, proj_eq_zero]

@[simp] theorem ker_proj : U.proj.ker = U := ext fun _ => U.proj_eq_zero _

@[simp] theorem range_proj : U.proj.range = ⊤ :=
  Hom.range_eq_top.mpr U.proj_surjective

@[simp] theorem len_proj_map (V : X.Cut) : len (U.proj.map V) = gap V U := by
  rw [Hom.len_map, ker_proj]

@[simp] theorem vol_quot : U.quot.vol = X.vol - len U := by
  simpa [gap] using U.len_proj_map ⊤

end Cut

namespace Hom

def restrict (f : X ⟶ₒ Y) (V : Y.Cut) (h : f.range ≤ V) : X ⟶ₒ V.sub :=
  ⟨fun x => ⟨f x, h (f.range_mem x)⟩, IsHom.of_comp_injective V.incl V.incl_injective f.ok⟩

@[simp] theorem incl_restrict (f : X ⟶ₒ Y) (V : Y.Cut) (h : f.range ≤ V) (x : X) :
    V.incl (f.restrict V h x) = f x := rfl

def descend (f : X ⟶ₒ Y) (U : X.Cut) (h : U ≤ f.ker) : U.quot ⟶ₒ Y :=
  ⟨QuotientAddGroup.lift U.sg f.toAdd h,
    IsHom.of_comp_surjective U.proj U.proj_surjective f.ok⟩

@[simp] theorem descend_proj (f : X ⟶ₒ Y) (U : X.Cut) (h : U ≤ f.ker) (x : X) :
    f.descend U h (U.proj x) = f x := rfl

variable (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut)

def subMap (h : f.map U ≤ V) : U.sub ⟶ₒ V.sub :=
  (f.comp U.incl).restrict V (by rwa [range, comp_map, map_top, Cut.range_incl])

@[simp] theorem incl_subMap (h : f.map U ≤ V) (x : U.sub) :
    V.incl (f.subMap U V h x) = f (U.incl x) := rfl

def quotMap (h : f.map U ≤ V) : U.quot ⟶ₒ V.quot :=
  (V.proj.comp f).descend U (fun _ hx => mem_ker.mpr ((V.proj_eq_zero _).mpr (h (f.map_mem hx))))

@[simp] theorem quotMap_proj (h : f.map U ≤ V) (x : X) :
    f.quotMap U V h (U.proj x) = V.proj (f x) := rfl

end Hom

namespace Cut

variable (D N : X.Cut)

/-- The interval (upper modulo lower-intersect-upper); denominator first,
no order hypothesis. -/
abbrev interval : C.Obj := (D.proj.map N).sub

@[simp] theorem vol_interval : (D.interval N).vol = gap N D := by
  rw [interval, vol_sub, len_proj_map]

def cls : N.sub ⟶ₒ D.interval N := D.proj.subMap N _ le_rfl

@[simp] theorem incl_cls (x : N.sub) :
    (D.proj.map N).incl (D.cls N x) = D.proj (N.incl x) := rfl


theorem cls_surjective : Function.Surjective (D.cls N) := by
  intro y
  obtain ⟨x,hx,e⟩ := Hom.mem_map.mp ((D.proj.map N).incl_mem y)
  exact ⟨⟨x,hx⟩, (D.proj.map N).incl_injective e⟩

@[simp] theorem cls_eq_zero (x : N.sub) : D.cls N x = 0 ↔ N.incl x ∈ D := by
  rw [← (D.proj.map N).incl_injective.eq_iff, map_zero, incl_cls, proj_eq_zero]

end Cut

namespace Hom

variable (f : X ⟶ₒ Y) (D N : X.Cut) (E M : Y.Cut)

def intervalMap (hd : f.map D ≤ E) (hn : f.map N ≤ M) :
    D.interval N ⟶ₒ E.interval M :=
  (f.quotMap D E hd).subMap _ _ (by
    rw [map_le]
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    rw [quotMap_proj]
    exact E.proj.map_mem (hn (f.map_mem hx)))

@[simp] theorem intervalMap_cls (hd : f.map D ≤ E) (hn : f.map N ≤ M) (x : N.sub) :
    f.intervalMap D N E M hd hn (D.cls N x) = E.cls M (f.subMap N M hn x) := rfl

end Hom
end OAI.NumberTheory.ShaFiniteness.Stage.Obj
