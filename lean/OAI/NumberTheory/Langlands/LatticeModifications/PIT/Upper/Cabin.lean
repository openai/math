module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Support
public import OAI.NumberTheory.Langlands.DG.Cpx

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


/-!
Finite cells of a complex and thin coefficient supports.
-/

structure Cabin (P : e.Packet → Prop) (_ : Region M) where
  obj : e.Packet
  ok : P obj

open cpx

namespace Cabin

variable {P : e.Packet → Prop} {r : Region M}

def h (x y : Cabin P r) : Submodule ℚ (x.obj ⟶ y.obj) where
  carrier := {f | Supported r f}
  zero_mem' := .zero
  add_mem' := Supported.add
  smul_mem' c _ a := a.smul c

instance : SmallCategory (Cabin P r) where
  Hom x y := h x y
  id _ := ⟨_,Supported.id _⟩
  comp f g := ⟨_,Supported.comp f.property g.property⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc ..)

instance : Preadditive (Cabin P r) where
  homGroup x y := inferInstanceAs (AddCommGroup (h x y))
  add_comp _ _ _ _ _ _ := Subtype.ext (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := Subtype.ext (Preadditive.comp_add ..)

instance : Linear ℚ (Cabin P r) where
  homModule x y := inferInstanceAs (Module ℚ (h x y))
  smul_comp _ _ _ _ _ _ := Subtype.ext (Linear.smul_comp ..)
  comp_smul _ _ _ _ _ _ := Subtype.ext (Linear.comp_smul ..)

variable (P r)

@[instance_reducible]
def inc : Cabin P r ⥤ e.Packet where
  obj := obj
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (inc P r).Additive where
  map_add := rfl


lemma lifts {X : (cpx e.Packet).Obj} (p : ∀ i, P (X.cell i))
    (s : ∀ i j, Supported r (X.d i j)) :
    ∃ Y, (map (inc P r)).obj Y = X := by
  refine ⟨cpx.mk X.idx (fun i => ⟨_,p i⟩) X.shift (fun i j => ⟨_,s i j⟩)
    (fun i j h => Subtype.ext (X.d_zero _ _ h)) ?_,rfl⟩
  intro i j
  have inj {x y} : Function.Injective ((inc P r).map (X := x) (Y := y)) := fun _ _ => Subtype.ext
  apply inj
  rw [Functor.map_sum,Functor.map_zero]
  exact X.d_sq _ _

end Cabin

lemma vessel (X : (cpx e.Packet).Obj) :
    ∃ r, ThinZone e.st.U r ∧
      ∃ (C : Type) (_ : SmallCategory C) (_ : Preadditive C) (_ : Linear ℚ C)
        (F : C ⥤ e.Packet) (_ : F.Additive),
        (∀ {x y : C} (f : x ⟶ y), Supported r (F.map f)) ∧
        (∀ x, F.obj x ∈ Set.range X.cell) ∧
        ∃ Y, (map F).obj Y = X := by
  obtain ⟨r,t,w⟩ := supported_family fun i : X.idx × X.idx => X.d i.1 i.2
  exact ⟨_,t,_,_,_,_,Cabin.inc (· ∈ Set.range X.cell) r,_,
    fun f => f.property,fun x => x.ok,
    Cabin.lifts _ _ (fun i => ⟨i,rfl⟩) (fun i j => w (i,j))⟩


end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
