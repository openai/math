module

public import OAI.NumberTheory.Langlands.QFree

/-!
# Functoriality of ℚ-linearization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.QFree
open CategoryTheory

universe v v' v'' u u' u''
variable {C : Type u} {D : Type u'} {E : Type u''}
  [Category.{v} C] [Category.{v'} D] [Category.{v''} E]

section
variable [Preadditive D] [Linear ℚ D] (F G : QFree C ⥤ D)
  [F.Additive] [G.Additive] [F.Linear ℚ] [G.Linear ℚ]

theorem naturality (f : ∀ x, F.obj x ⟶ G.obj x)
    (h : ∀ x y (a : x.obj ⟶ y.obj), F.map (gen a) ≫ f y = f x ≫ G.map (gen a))
    (x y : QFree C) (a : x ⟶ y) : F.map a ≫ f y = f x ≫ G.map a := by
  induction a using induction with
  | zero => simp
  | add _ _ ih ih' => rw [F.map_add, G.map_add, Preadditive.add_comp, Preadditive.comp_add, ih, ih']
  | smul _ _ ih => rw [F.map_smul, G.map_smul, Linear.smul_comp, Linear.comp_smul, ih]
  | gen a => exact h _ _ a

theorem ext_functor (ho : ∀ x, F.obj x = G.obj x)
    (h : ∀ x y (a : x.obj ⟶ y.obj),
      F.map (gen a) ≫ eqToHom (ho y) = eqToHom (ho x) ≫ G.map (gen a)) :
    F = G := by
  refine CategoryTheory.Functor.ext ho fun x y a => ?_
  rw [← Category.assoc, ← naturality F G (fun x => eqToHom (ho x)) h]
  simp

end

/-- Linearize a functor. -/
def map (F : C ⥤ D) : QFree C ⥤ QFree D :=
  lift (F ⋙ inclusion)

instance (F : C ⥤ D) : (map F).Additive := by unfold map; infer_instance
instance (F : C ⥤ D) : (map F).Linear ℚ := by unfold map; infer_instance

theorem map_obj (F : C ⥤ D) (x : QFree C) : (map F).obj x = of (F.obj x.obj) := rfl

@[simp] theorem map_gen (F : C ⥤ D) {x y : QFree C} (a : x.obj ⟶ y.obj) :
    (map F).map (gen a) = gen (F.map a) := lift_gen (F ⋙ inclusion) _

set_option backward.isDefEq.respectTransparency.types false in
theorem map_id : map (𝟭 C) = 𝟭 (QFree C) := by
  refine ext_functor _ _ (fun x => rfl) ?_
  intro x y a
  rw [map_gen]
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  simp

theorem map_comp (F : C ⥤ D) (G : D ⥤ E) :
    map (F ⋙ G) = map F ⋙ map G := by
  refine ext_functor _ _ (fun x => rfl) ?_
  intro x y a
  erw [Functor.comp_map, map_gen, map_gen, map_gen]
  change _ ≫ 𝟙 _ = 𝟙 _ ≫ _
  erw [Category.comp_id, Category.id_comp]
  rfl

end OAI.NumberTheory.Langlands.QFree
