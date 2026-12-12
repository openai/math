module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Map
import OAI.NumberTheory.Transcendence.MumfordTate.Refine.Free

/-!
# Lifting cells along a faithful functor

Also preservation of full faithfulness by `Cell.mapFunctor`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

universe v u v' u'
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  (F : C ⥤ D)

namespace ZArrow
variable {X Y : C}

lemma mapZ_injective [F.Faithful] : Function.Injective (mapZ F : (X ⟶ℤ Y) → _) :=
  FreeAbelianGroup.map_injective F.map_injective

lemma mapZ_surjective [F.Full] : Function.Surjective (mapZ F : (X ⟶ℤ Y) → _) :=
  fun a => (FreeAbelianGroup.mem_range_map F.map a).mpr (fun f _ => F.map_surjective f)

end ZArrow

namespace Cell
open ZArrow

variable [F.Faithful] {A B : Cell C}

lemma mapMap_injective : Function.Injective (mapMap F : (A ⟶ B) → _) :=
  fun _ _ h => Hom.ext fun i j => mapZ_injective F (congrArg (fun f => f.f i j) h)

instance : (mapFunctor F).Faithful where
  map_injective h := mapMap_injective F h

lemma exists_of_mapMap (f : A.map F ⟶ B.map F)
    (h : ∀ i j, ∃ g, mapZ F g = f.f i j) : ∃ g, mapMap F g = f := by
  choose g hg using h
  refine ⟨⟨g, ?_, ?_⟩, Hom.ext hg⟩
  · intro i j hij
    apply mapZ_injective F
    rw [hg, f.f_deg i j hij, mapZ_zero]
  · intro i k
    apply mapZ_injective F
    simp only [mapZ_sum, mapZ_comp, hg]
    exact f.comm i k

section
variable [F.Full]

lemma mapMap_surjective : Function.Surjective (mapMap F : (A ⟶ B) → _) :=
  fun f => exists_of_mapMap F f (fun i j => mapZ_surjective F (f.f i j))

instance : (mapFunctor F).Full where
  map_surjective := mapMap_surjective F

def preimage (f : A.map F ⟶ B.map F) : A ⟶ B :=
  (mapFunctor F).preimage f

@[simp] lemma mapMap_preimage (f : A.map F ⟶ B.map F) : mapMap F (preimage F f) = f :=
  (mapFunctor F).map_preimage _

@[simp] lemma preimage_mapMap (f : A ⟶ B) : preimage F (mapMap F f) = f :=
  mapMap_injective F (mapMap_preimage F _)


def preimageIso (e : A.map F ≅ B.map F) : A ≅ B :=
  (mapFunctor F).preimageIso e

@[simp] lemma preimageIso_hom (e : A.map F ≅ B.map F) :
    (preimageIso F e).hom = preimage F e.hom := rfl
@[simp] lemma preimageIso_inv (e : A.map F ≅ B.map F) :
    (preimageIso F e).inv = preimage F e.inv := rfl

end

section

variable (A : Cell D) (Y : A.ι → D) (e : ∀ i, Y i ≅ A.X i)

/-- Replace the vertices with isomorphic ones. -/
@[implicit_reducible] def replace : Cell D where
  ι := A.ι
  deg := A.deg
  X := Y
  d i j := comp (of (e i).hom) (comp (A.d i j) (of (e j).inv))
  d_deg i j hij := by simp [A.d_deg i j hij]
  dd i k := by
    have cancel (j) {Z} (g : A.X j ⟶ℤ Z) :
        comp (of (e j).inv) (comp (of (e j).hom) g) = g := by
      rw [← assoc]; simp
    simp only [assoc, cancel]
    rw [← comp_sum]
    simp [← assoc (A.d ..), ← sum_comp]

@[simp] lemma replace_ι : (A.replace Y e).ι = A.ι := rfl
@[simp] lemma replace_deg : (A.replace Y e).deg = A.deg := rfl
@[simp] lemma replace_X : (A.replace Y e).X = Y := rfl
@[simp] lemma replace_d (i j) :
    (A.replace Y e).d i j = comp (of (e i).hom) (comp (A.d i j) (of (e j).inv)) := rfl

def replaceIso : A.replace Y e ≅ A :=
  diagIso (Equiv.refl _) (fun i => of (e i).hom) (fun i => of (e i).inv)
    (fun _ => rfl) (by simp [assoc]) (by simp) (by simp)

lemma replaceIso_hom_spot (i) :
    (A.replaceIso Y e).hom.Spot i i (of (e i).hom) := by
  unfold replaceIso
  exact diagIso_hom_spot ..

lemma replaceIso_inv_spot (i) :
    (A.replaceIso Y e).inv.Spot i i (of (e i).inv) := by
  unfold replaceIso
  exact diagIso_inv_spot ..

end

variable (A : Cell D) (Y : A.ι → C) (e : ∀ i, F.obj (Y i) ≅ A.X i)
    (h : ∀ i j, ∃ d, mapZ F d = (A.replace (fun i => F.obj (Y i)) e).d i j)

/-- Lift a cell with prescribed lift of vertices. -/
@[implicit_reducible] def lift : Cell C where
  ι := A.ι
  deg := A.deg
  X := Y
  d i j := (h i j).choose
  d_deg i j hij := by
    apply mapZ_injective F
    rw [(h i j).choose_spec, mapZ_zero]
    exact (A.replace (fun i => F.obj (Y i)) e).d_deg i j hij
  dd i k := by
    apply mapZ_injective F
    simp only [mapZ_sum, mapZ_comp, (h _ _).choose_spec, mapZ_zero]
    exact (A.replace (fun i => F.obj (Y i)) e).dd i k

@[simp] lemma lift_ι : (A.lift F Y e h).ι = A.ι := rfl
@[simp] lemma lift_deg : (A.lift F Y e h).deg = A.deg := rfl
@[simp] lemma lift_X : (A.lift F Y e h).X = Y := rfl

@[simp] lemma mapZ_lift_d (i j) :
    mapZ F ((A.lift F Y e h).d i j) =
      comp (of (e i).hom) (comp (A.d i j) (of (e j).inv)) :=
  (h i j).choose_spec

def liftIso : (A.lift F Y e h).map F ≅ A :=
  diagIso (Equiv.refl _) (fun i => of (e i).hom) (fun i => of (e i).inv)
    (fun _ => rfl) (by simp [assoc]) (by simp) (by simp)

lemma liftIso_hom_spot (i) :
    (A.liftIso F Y e h).hom.Spot i i (of (e i).hom) := by
  unfold liftIso
  exact diagIso_hom_spot ..

lemma liftIso_inv_spot (i) :
    (A.liftIso F Y e h).inv.Spot i i (of (e i).inv) := by
  unfold liftIso
  exact diagIso_inv_spot ..

lemma essImage_mapFunctor [F.Full] (ha : ∀ i, F.essImage (A.X i)) :
    (mapFunctor F).essImage A := by
  choose Y e using ha
  exact ⟨_, ⟨A.liftIso F Y (fun i => (e i).some) (fun _ _ => mapZ_surjective F _)⟩⟩

instance [F.Full] [F.EssSurj] : (mapFunctor F).EssSurj :=
  ⟨fun _ => essImage_mapFunctor _ _ (fun _ => Functor.EssSurj.mem_essImage _ _)⟩

end Cell
end OAI.NumberTheory.Transcendence
