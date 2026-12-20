module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Hom

/-! Exactness, gaps, isomorphisms. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}

namespace Hom

variable {f : X ⟶ₒ Y} {U : X.Cut} {V : Y.Cut}

@[simp] theorem comp_id (f : X ⟶ₒ Y) : f.comp X.id = f := rfl
@[simp] theorem id_comp (f : X ⟶ₒ Y) : Y.id.comp f = f := rfl
theorem assoc {W : C.Obj} (h : Z ⟶ₒ W) (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem id_map (U : X.Cut) : X.id.map U = U := by ext; simp [mem_map]
@[simp] theorem id_comap (U : X.Cut) : X.id.comap U = U := rfl

theorem comp_comap (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (V : Z.Cut) :
    (g.comp f).comap V = f.comap (g.comap V) := rfl

theorem comp_map (g : Y ⟶ₒ Z) (f : X ⟶ₒ Y) (U : X.Cut) :
    (g.comp f).map U = g.map (f.map U) := by
  apply eq_of_forall_ge_iff; intro V; rw [gc, comp_comap, gc, gc]

@[simp] theorem map_bot (f : X ⟶ₒ Y) : f.map ⊥ = ⊥ := f.gc.l_bot
@[simp] theorem comap_top (f : X ⟶ₒ Y) : f.comap ⊤ = ⊤ := f.gc.u_top


theorem map_sup (f : X ⟶ₒ Y) (U W : X.Cut) : f.map (U ⊔ W) = f.map U ⊔ f.map W :=
  f.gc.l_sup
theorem comap_inf (f : X ⟶ₒ Y) (V W : Y.Cut) :
    f.comap (V ⊓ W) = f.comap V ⊓ f.comap W := rfl

theorem map_inf_comap (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut) :
    f.map (U ⊓ f.comap V) = f.map U ⊓ V := by
  ext
  simp only [mem_map, Cut.mem_inf, mem_comap]
  exact ⟨by rintro ⟨x,⟨a,b⟩,rfl⟩; exact ⟨⟨_,a,rfl⟩,b⟩,
    by rintro ⟨⟨x,a,rfl⟩,b⟩; exact ⟨x,⟨a,b⟩,rfl⟩⟩

theorem map_comap (f : X ⟶ₒ Y) (V : Y.Cut) :
    f.map (f.comap V) = f.range ⊓ V := by simpa using f.map_inf_comap ⊤ V

theorem comap_sup_map (f : X ⟶ₒ Y) (V : Y.Cut) (U : X.Cut) :
    f.comap (V ⊔ f.map U) = f.comap V ⊔ U := by
  apply le_antisymm
  · intro x hx
    obtain ⟨y,hy,_,⟨z,hz,rfl⟩,e⟩ := Cut.mem_sup.mp (mem_comap.mp hx)
    refine Cut.mem_sup.mpr ⟨x-z,?_,z,hz,sub_add_cancel _ _⟩
    rwa [mem_comap, map_sub, ← e, toAdd_apply, add_sub_cancel_right]
  · exact sup_le (f.comap_mono le_sup_left) ((f.gc _ _).mp le_sup_right)

theorem comap_map (f : X ⟶ₒ Y) (U : X.Cut) :
    f.comap (f.map U) = f.ker ⊔ U := by simpa using f.comap_sup_map ⊥ U

theorem gap_map (f : X ⟶ₒ Y) (U : X.Cut) (V : Y.Cut) :
    gap (f.map U) V = gap U (f.comap V) := by
  have h : f.ker ≤ f.comap V := f.comap_mono bot_le
  rw [gap, ← map_inf_comap, len_map, len_map, gap, gap, inf_assoc, inf_eq_right.mpr h,
      sub_sub_sub_cancel_right]
  rfl

theorem ker_eq_bot : f.ker = ⊥ ↔ Function.Injective f := by
  constructor
  · intro e x y hxy
    rw [← sub_eq_zero, ← Cut.mem_bot, ← e, mem_ker, map_sub, hxy, sub_self]
  · intro hf
    apply le_bot_iff.mp
    intro x hx
    exact Cut.mem_bot.mpr (hf ((mem_ker.mp hx).trans (map_zero f).symm))

theorem range_eq_top : f.range = ⊤ ↔ Function.Surjective f := by
  rw [← top_le_iff, Cut.le_def]
  simp [mem_range, Function.Surjective]

theorem len_map_of_injective (h : Function.Injective f) (U : X.Cut) :
    len (f.map U) = len U := by simp [len_map, ker_eq_bot.mpr h, gap]

theorem comap_map_of_injective (h : Function.Injective f) (U : X.Cut) :
    f.comap (f.map U) = U := by rw [comap_map, ker_eq_bot.mpr h, bot_sup_eq]


theorem map_comap_of_surjective (h : Function.Surjective f) (V : Y.Cut) :
    f.map (f.comap V) = V := by rw [map_comap, range_eq_top.mpr h, top_inf_eq]

theorem vol_eq (h : Function.Bijective f) : X.vol = Y.vol := by
  simpa [range_eq_top.mpr h.2] using (len_map_of_injective h.1 ⊤).symm

end Hom

theorem IsHom.of_comp_injective {f : X → Y} (g : Y ⟶ₒ Z)
    (h : Function.Injective g) (hf : IsHom X Z (fun x => g (f x))) : IsHom X Y f :=
  ((hf.comp (fst ..)).eq (g.isHom.comp (snd ..))).congr fun _ => h.eq_iff

theorem IsHom.of_comp_surjective {g : Y → Z} (f : X ⟶ₒ Y)
    (h : Function.Surjective f) (hg : IsHom X Z (fun x => g (f x))) : IsHom Y Z g := by
  have p : (Y ×ₒ Z).IsCut (fun y => ∃ x, f x = y.1 ∧ g (f x) = y.2) :=
    IsCut.ex
      (((f.isHom.comp (snd ..)).eq ((fst ..).comp (fst ..))).and
        ((hg.comp (snd ..)).eq ((snd ..).comp (fst ..))))
  exact p.congr fun ⟨y,z⟩ => by
    obtain ⟨x,rfl⟩ := h y
    exact ⟨fun ⟨_,e₁,e₂⟩ => (congrArg g e₁).symm.trans e₂, fun h => ⟨x,rfl,h⟩⟩

structure Iso (X Y : C.Obj) extends hom : X ⟶ₒ Y where
  bijective : Function.Bijective hom

infixr:25 " ≅ₒ " => OAI.NumberTheory.ShaFiniteness.Stage.Obj.Iso

namespace Iso

instance : FunLike (X ≅ₒ Y) X Y := ⟨fun e => e.hom, by
  rintro ⟨_,_⟩ ⟨_,_⟩ h
  cases DFunLike.coe_injective (F := X ⟶ₒ Y) h
  rfl⟩
instance : AddMonoidHomClass (X ≅ₒ Y) X Y where
  map_zero e := map_zero e.hom
  map_add e := map_add e.hom

@[ext] theorem ext {e f : X ≅ₒ Y} (h : ∀ x, e x = f x) : e = f := DFunLike.ext _ _ h

theorem hom_apply (e : X ≅ₒ Y) (x : X) : e.hom x = e x := rfl

def toEquiv (e : X ≅ₒ Y) : X ≃+ Y :=
  AddEquiv.ofBijective e.hom.toAdd e.bijective

def refl (X : C.Obj) : X ≅ₒ X := ⟨X.id, Function.bijective_id⟩
def trans (e : X ≅ₒ Y) (f : Y ≅ₒ Z) : X ≅ₒ Z :=
  ⟨f.hom.comp e.hom, f.bijective.comp e.bijective⟩


theorem injective (e : X ≅ₒ Y) : Function.Injective e := e.bijective.1
theorem surjective (e : X ≅ₒ Y) : Function.Surjective e := e.bijective.2

def symm (e : X ≅ₒ Y) : Y ≅ₒ X :=
  ⟨⟨e.toEquiv.symm, IsHom.of_comp_injective e.hom e.injective (by
    show IsHom Y Y (fun y => e.toEquiv (e.toEquiv.symm y))
    simpa using IsHom.id Y)⟩,
   e.toEquiv.symm.bijective⟩

@[simp] theorem refl_apply (x : X) : refl X x = x := rfl
@[simp] theorem trans_apply (e : X ≅ₒ Y) (f : Y ≅ₒ Z) (x : X) :
    e.trans f x = f (e x) := rfl
@[simp] theorem symm_apply_apply (e : X ≅ₒ Y) (x : X) :
    e.symm (e x) = x := e.toEquiv.symm_apply_apply _
@[simp] theorem apply_symm_apply (e : X ≅ₒ Y) (y : Y) :
    e (e.symm y) = y := e.toEquiv.apply_symm_apply _

theorem vol_eq (e : X ≅ₒ Y) : X.vol = Y.vol := Hom.vol_eq e.bijective

end Iso

def transportIso (X : C.Obj) {β : Type 1} [AddCommGroup β] (e : X ≃+ β) :
    X ≅ₒ X.transport e :=
  ⟨⟨_, IsHom.wire (C.wtrans _ e)⟩, e.bijective⟩


section prod

theorem inl_injective : Function.Injective (inl X Y) :=
  fun _ _ h => congrArg Prod.fst h
theorem inr_injective : Function.Injective (inr X Y) :=
  fun _ _ h => congrArg Prod.snd h

variable (U : X.Cut) (V : Y.Cut)

@[simp] theorem fst_map_prod : (fst X Y).map (U.prod V) = U := by
  apply le_antisymm (Hom.map_le.mpr fun _ h => (Cut.mem_prod.mp h).1)
  intro x hx
  exact Hom.mem_map.mpr ⟨(x,0), ⟨hx,V.zero_mem⟩, rfl⟩

@[simp] theorem snd_map_prod : (snd X Y).map (U.prod V) = V := by
  apply le_antisymm (Hom.map_le.mpr fun _ h => (Cut.mem_prod.mp h).2)
  intro x hx
  exact Hom.mem_map.mpr ⟨(0,x), ⟨U.zero_mem,hx⟩, rfl⟩

@[simp] theorem Cut.len_prod : len (U.prod V) = len U + len V := by
  have e : U.prod V ⊓ (fst X Y).ker = (inr X Y).map V := by
    ext ⟨x,y⟩
    rw [mem_inf, mem_prod, Hom.mem_ker, Hom.mem_map]
    change (x ∈ U ∧ y ∈ V) ∧ x = 0 ↔ ∃ z ∈ V, (0,z) = (x,y)
    constructor
    · rintro ⟨⟨_,h⟩,rfl⟩; exact ⟨_,h,rfl⟩
    · rintro ⟨_,h,e⟩; cases e; exact ⟨⟨U.zero_mem,h⟩,rfl⟩
  rw [← (fst X Y).rank, fst_map_prod, e, Hom.len_map_of_injective inr_injective]

@[simp] theorem Cut.prod_top_top : (⊤ : X.Cut).prod (⊤ : Y.Cut) = ⊤ := by ext; simp
@[simp] theorem vol_prod (X Y : C.Obj) : (X ×ₒ Y).vol = X.vol + Y.vol := by
  simpa using Cut.len_prod (⊤ : X.Cut) (⊤ : Y.Cut)

end prod
end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage

/-- Essentially small (in the same universe as object elements). -/
class Bounded (C : Stage) : Prop where
  skeleton : ∃ (ι : Type 1) (Y : ι → C.Obj), ∀ X, ∃ i, Nonempty (X ≅ₒ Y i)

end OAI.NumberTheory.ShaFiniteness.Stage
