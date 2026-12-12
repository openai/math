module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops

/-!
# Applying functors to cells

* `ZArrow.mapZ`.
* `A.map F`, `Cell.mapMap F f`, `A.mapTrans τ`, `A.mapCompIso F G`.
* `mapSingleIso`, `mapConeIso`, `mapPairIso`, `mapShiftIso`.

Also API `Cell.Hom.Spot` asserting a matrix has given `ij`
entry, isolated in both row and column. This composes and is
preserved by many operations. Handy for coherence checks: reduce
to comparing entries by `ext`, then compute composite `Spot`s
and use `.compare`, `.post`, `.pre`. See e.g. `mapTrans_naturality`.

Tip: when composing spot facts, give the morphism and index
explicitly in the `*_spot` facts (so elaboration doesn't try
inferring a morphism from reduced entries). For coherence
related to map composition, consider
`attribute [local implicit_reducible] CategoryTheory.Functor.comp CategoryTheory.Functor.id`
`attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj`.
-/

@[expose] public section
noncomputable section
open CategoryTheory
open FreeAbelianGroup (of)

namespace OAI.NumberTheory.Transcendence

universe v u v' u' v'' u''
variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
  {E : Type u''} [Category.{v''} E]


/-- Version of `Functor.comp_obj` for dsimp, to use with
`attribute [local implicit_reducible] CategoryTheory.Functor.comp`. -/
lemma Cell.functor_comp_obj (F : C ⥤ D) (G : D ⥤ E) (X : C) :
    (F ⋙ G).obj X = G.obj (F.obj X) := rfl
lemma Cell.functor_id_obj (X : C) : (𝟭 C).obj X = X := rfl
attribute [local simp] Cell.functor_comp_obj Cell.functor_id_obj

namespace ZArrow
variable (F : C ⥤ D) {X Y Z : C}

def mapZAdd : (X ⟶ℤ Y) →+ (F.obj X ⟶ℤ F.obj Y) := FreeAbelianGroup.map F.map

/-- Applying a functor to formal sums. -/
def mapZ (f : X ⟶ℤ Y) : F.obj X ⟶ℤ F.obj Y := mapZAdd F f

@[simp] lemma mapZAdd_apply (f : X ⟶ℤ Y) : mapZAdd F f = mapZ F f := rfl

@[simp] lemma mapZ_zero : mapZ F (0 : X ⟶ℤ Y) = 0 := map_zero (mapZAdd F)
@[simp] lemma mapZ_add (f g : X ⟶ℤ Y) : mapZ F (f + g) = mapZ F f + mapZ F g :=
  map_add (mapZAdd F) f g
@[simp] lemma mapZ_sub (f g : X ⟶ℤ Y) : mapZ F (f - g) = mapZ F f - mapZ F g :=
  map_sub (mapZAdd F) f g
@[simp] lemma mapZ_neg (f : X ⟶ℤ Y) : mapZ F (-f) = -mapZ F f := map_neg (mapZAdd F) f
@[simp] lemma mapZ_nsmul (n : ℕ) (f : X ⟶ℤ Y) : mapZ F (n • f) = n • mapZ F f :=
  map_nsmul (mapZAdd F) n f
@[simp] lemma mapZ_zsmul (n : ℤ) (f : X ⟶ℤ Y) : mapZ F (n • f) = n • mapZ F f :=
  map_zsmul (mapZAdd F) n f

@[simp] lemma mapZ_of (f : X ⟶ Y) : mapZ F (of f) = of (F.map f) :=
  FreeAbelianGroup.map_of_apply _

@[simp] lemma mapZ_comp (f : X ⟶ℤ Y) (g : Y ⟶ℤ Z) :
    mapZ F (comp f g) = comp (mapZ F f) (mapZ F g) := by
  induction f using FreeAbelianGroup.induction_on <;> try solve | simp [*]
  induction g using FreeAbelianGroup.induction_on <;> simp_all

@[simp] lemma mapZ_delta {ι : Type*} (X : ι → C) (i j : ι) :
    mapZ F (delta X i j) = delta (fun i => F.obj (X i)) i j := by
  obtain rfl | ne := eq_or_ne i j <;> simp_all

@[simp] lemma id_mapZ (f : X ⟶ℤ Y) : mapZ (𝟭 C) f = f := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

@[simp] lemma comp_mapZ (G : D ⥤ E) (f : X ⟶ℤ Y) :
    mapZ (F ⋙ G) f = mapZ G (mapZ F f) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma naturality {F G : C ⥤ D} (τ : F ⟶ G) (f : X ⟶ℤ Y) :
    comp (mapZ F f) (of (τ.app Y)) = comp (of (τ.app X)) (mapZ G f) := by
  induction f using FreeAbelianGroup.induction_on <;> simp [*]

lemma mapZ_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ℤ Y)) :
    mapZ F (∑ i ∈ s, f i) = ∑ i ∈ s, mapZ F (f i) :=
  map_sum (mapZAdd F) f s

end ZArrow

namespace Cell
open ZArrow

variable {A B L : Cell C}

/-- An entry isolated in both row and column. -/
structure Hom.Spot (f : A ⟶ B) (i : A.ι) (j : B.ι) (a : A.X i ⟶ℤ B.X j) : Prop
    extends Hom.Row f i j a where
  off' (k : A.ι) : k ≠ i → f.f k j = 0

namespace Hom.Spot
variable {f : A ⟶ B} {i : A.ι} {j : B.ι} {a a' : A.X i ⟶ℤ B.X j}

lemma congr (h : f.Spot i j a) (e : a = a') : f.Spot i j a' := e ▸ h

lemma id (i : A.ι) : Hom.Spot (𝟙 A) i i (of (𝟙 _)) :=
  ⟨Row.id _, fun _ h => by simp [h]⟩

/-- Compare entries in a row. -/
lemma compare {g : A ⟶ B} (h : f.Spot i j a) (h' : g.Spot i j a') (e : a = a') (k : B.ι) :
    f.f i k = g.f i k := (h.congr e).toRow.unique h'.toRow k

lemma post (h : f.Spot i j a) (g : B ⟶ L) (k : L.ι) :
    (f ≫ g).f i k = comp a (g.f j k) := h.toRow.comp_entry g k

lemma pre (h : f.Spot i j a) (g : L ⟶ A) (k : L.ι) :
    (g ≫ f).f k j = comp (g.f k i) a := by
  rw [comp_f, Fintype.sum_eq_single i (fun l hl => by simp [h.off' _ hl]), h.eq]

lemma inverse {e : A ≅ B} (h : e.hom.Spot i j a) (b : B.X j ⟶ℤ A.X i)
    (ab : comp a b = of (𝟙 _)) (ba : comp b a = of (𝟙 _)) :
    e.inv.Spot j i b := by
  have r (k : A.ι) : e.inv.f j k = comp b (delta A.X i k) := by
    rw [← id_comp (e.inv.f j k), ← ba, assoc, ← h.post, e.hom_inv_id, id_f]
  have c (k : B.ι) : e.inv.f k i = comp (delta B.X k j) b := by
    rw [← comp_id (e.inv.f k i), ← ab, ← assoc, ← h.pre, e.inv_hom_id, id_f]
  exact ⟨⟨by simp [r], fun _ hk => by simp [r, Ne.symm hk]⟩, fun _ hk => by simp [c, hk]⟩

lemma comp {g : B ⟶ L} {k} {b} (h : f.Spot i j a) (h' : g.Spot j k b) :
    (f ≫ g).Spot i k (comp a b) :=
  ⟨h.toRow.comp h'.toRow, fun _ hl => by rw [h'.pre, h.off' _ hl, zero_comp]⟩

lemma shift (h : f.Spot i j a) (n : ℤ) : (shiftMap f n).Spot i j a :=
  ⟨⟨h.eq, h.off⟩, h.off'⟩

end Hom.Spot

section diag
variable (e : A.ι ≃ B.ι) (a : ∀ i, A.X i ⟶ℤ B.X (e i)) (b : ∀ i, B.X (e i) ⟶ℤ A.X i)

lemma diag_spot (deg comm) (i) : (diag e a deg comm).Spot i (e i) (a i) :=
  ⟨diag_row .., fun _ hk => by simp [diag_f, e.injective.ne hk]⟩

lemma diagIso_hom_spot (deg comm ab ba) (i) :
    (diagIso e a b deg comm ab ba).hom.Spot i (e i) (a i) :=
  diag_spot e a deg comm i

lemma diagIso_inv_spot (deg comm ab ba) (i) :
    (diagIso e a b deg comm ab ba).inv.Spot (e i) i (b i) :=
  (diagIso_hom_spot ..).inverse _ (ab i) (ba i)

end diag

/-- Apply a functor. -/
@[implicit_reducible] def map (A : Cell C) (F : C ⥤ D) : Cell D where
  ι := A.ι
  deg := A.deg
  X i := F.obj (A.X i)
  d i j := mapZ F (A.d i j)
  d_deg i j h := by rw [A.d_deg i j h, mapZ_zero]
  dd := by simp [← mapZ_comp, ← mapZ_sum]

variable (F : C ⥤ D)

@[simp] lemma map_ι : (A.map F).ι = A.ι := rfl
@[simp] lemma map_deg : (A.map F).deg = A.deg := rfl
@[simp] lemma map_X : (A.map F).X = fun i => F.obj (A.X i) := rfl
@[simp] lemma map_d (i j) : (A.map F).d i j = mapZ F (A.d i j) := rfl

def mapMap (f : A ⟶ B) : A.map F ⟶ B.map F where
  f i j := mapZ F (f.f i j)
  f_deg i j h := by rw [f.f_deg i j h, mapZ_zero]
  comm := by simp [← mapZ_comp, ← mapZ_sum, f.comm]

@[simp] lemma mapMap_f (f : A ⟶ B) (i j) : (mapMap F f).f i j = mapZ F (f.f i j) := rfl
@[simp] lemma mapMap_id (A : Cell C) : mapMap F (𝟙 A) = 𝟙 _ := by ext; simp
@[simp] lemma mapMap_comp (f : A ⟶ B) (g : B ⟶ L) :
    mapMap F (f ≫ g) = mapMap F f ≫ mapMap F g := by
  ext; simp [comp_f, mapZ_sum]

@[simp] lemma mapMap_zero : mapMap F (0 : A ⟶ B) = 0 := by ext; simp
@[simp] lemma mapMap_add (f g : A ⟶ B) : mapMap F (f + g) = mapMap F f + mapMap F g := by
  ext; simp
@[simp] lemma mapMap_sub (f g : A ⟶ B) : mapMap F (f - g) = mapMap F f - mapMap F g := by
  ext; simp
@[simp] lemma mapMap_neg (f : A ⟶ B) : mapMap F (-f) = -mapMap F f := by ext; simp
@[simp] lemma mapMap_nsmul (n : ℕ) (f : A ⟶ B) :
    mapMap F (n • f) = n • mapMap F f := by ext; simp
@[simp] lemma mapMap_zsmul (n : ℤ) (f : A ⟶ B) :
    mapMap F (n • f) = n • mapMap F f := by ext; simp

lemma mapMap_sum {ι : Type*} (s : Finset ι) (f : ι → (A ⟶ B)) :
    mapMap F (∑ i ∈ s, f i) = ∑ i ∈ s, mapMap F (f i) := by ext; simp [mapZ_sum]

lemma Hom.Row.map {f : A ⟶ B} {i j a} (h : f.Row i j a) :
    (mapMap F f).Row i j (mapZ F a) :=
  ⟨by simp [h.eq], fun _ hk => by simp [h.off _ hk]⟩

lemma Hom.Spot.map {f : A ⟶ B} {i j a} (h : f.Spot i j a) :
    (mapMap F f).Spot i j (mapZ F a) :=
  ⟨h.toRow.map F, fun _ hk => by simp [h.off' _ hk]⟩

@[implicit_reducible] def mapFunctor : Cell C ⥤ Cell D where
  obj A := A.map F
  map := mapMap F
  map_id := mapMap_id F
  map_comp := mapMap_comp F

@[simp] lemma mapFunctor_obj : (mapFunctor F).obj A = A.map F := rfl
@[simp] lemma mapFunctor_map (f : A ⟶ B) : (mapFunctor F).map f = mapMap F f := rfl

def mapIso (e : A ≅ B) : A.map F ≅ B.map F := (mapFunctor F).mapIso e

@[simp] lemma mapIso_hom (e : A ≅ B) : (mapIso F e).hom = mapMap F e.hom := rfl
@[simp] lemma mapIso_inv (e : A ≅ B) : (mapIso F e).inv = mapMap F e.inv := rfl

instance (f : A ⟶ B) [IsIso f] : IsIso (mapMap F f) :=
  (mapIso F (asIso f)).isIso_hom

section nat
variable (A) {F} {G H : C ⥤ D}

def mapTrans (τ : F ⟶ G) : A.map F ⟶ A.map G :=
  diag (Equiv.refl _) (fun i => of (τ.app (A.X i)))
    (fun _ => rfl) (fun i j => (naturality τ (A.d i j)).symm)

lemma mapTrans_spot (τ : F ⟶ G) (i) :
    (A.mapTrans τ).Spot i i (of (τ.app (A.X i))) := by
  unfold mapTrans
  exact diag_spot ..

lemma mapTrans_f (τ : F ⟶ G) (i j) :
    (A.mapTrans τ).f i j =
      comp (of (τ.app (A.X i))) (delta (A.map G).X i j) := rfl

@[simp] lemma mapTrans_id (F : C ⥤ D) : A.mapTrans (𝟙 F) = 𝟙 _ := by
  ext
  simp [mapTrans_f]

@[simp] lemma mapTrans_comp (τ : F ⟶ G) (υ : G ⟶ H) :
    A.mapTrans (τ ≫ υ) = A.mapTrans τ ≫ A.mapTrans υ := by
  ext i
  exact (mapTrans_spot A (τ ≫ υ) i).compare
    ((mapTrans_spot A τ i).comp (mapTrans_spot A υ i)) (by simp) _

@[reassoc] lemma mapTrans_naturality {A : Cell C} (τ : F ⟶ G) (f : A ⟶ B) :
    mapMap F f ≫ B.mapTrans τ = A.mapTrans τ ≫ mapMap G f := by
  ext i j
  rw [(mapTrans_spot B τ j).pre, (mapTrans_spot A τ i).post]
  exact naturality _ _

@[simps hom inv] def mapNatIso (e : F ≅ G) : A.map F ≅ A.map G where
  hom := A.mapTrans e.hom
  inv := A.mapTrans e.inv
  hom_inv_id := by rw [← mapTrans_comp, e.hom_inv_id, mapTrans_id]
  inv_hom_id := by rw [← mapTrans_comp, e.inv_hom_id, mapTrans_id]

instance (τ : F ⟶ G) [IsIso τ] : IsIso (A.mapTrans τ) :=
  (A.mapNatIso (asIso τ)).isIso_hom

end nat

/-! ## Comparison isomorphisms -/

def mapIdIso (A : Cell C) : A.map (𝟭 C) ≅ A :=
  sameIso _ (fun _ => rfl) (fun _ _ => id_mapZ _)

def mapCompIso (A : Cell C) (F : C ⥤ D) (G : D ⥤ E) :
    A.map (F ⋙ G) ≅ (A.map F).map G :=
  sameIso _ (fun _ => rfl) (fun _ _ => comp_mapZ _ _ _)

def mapShiftIso (A : Cell C) (F : C ⥤ D) (n : ℤ) :
    (A.shift n).map F ≅ (A.map F).shift n :=
  sameIso _ (fun _ => rfl) (fun _ _ => mapZ_zsmul _ _ _)

section
variable (A) (G : D ⥤ E) (n : ℤ)

@[simp] lemma mapIdIso_hom_f : (mapIdIso A).hom.f = delta A.X := rfl
lemma mapIdIso_hom_spot (i) :
    (mapIdIso A).hom.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapIdIso_inv_f : (mapIdIso A).inv.f = delta A.X := rfl
lemma mapIdIso_inv_spot (i) :
    (mapIdIso A).inv.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapCompIso_hom_f : (mapCompIso A F G).hom.f = delta ((A.map F).map G).X := rfl
lemma mapCompIso_hom_spot (i) :
    (mapCompIso A F G).hom.Spot i i (of (𝟙 (G.obj (F.obj (A.X i))))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapCompIso_inv_f : (mapCompIso A F G).inv.f = delta ((A.map F).map G).X := rfl
lemma mapCompIso_inv_spot (i) :
    (mapCompIso A F G).inv.Spot i i (of (𝟙 (G.obj (F.obj (A.X i))))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapShiftIso_hom_f : (mapShiftIso A F n).hom.f = delta (A.map F).X := rfl
lemma mapShiftIso_hom_spot (i) :
    (mapShiftIso A F n).hom.Spot i i (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma mapShiftIso_inv_f : (mapShiftIso A F n).inv.f = delta (A.map F).X := rfl
lemma mapShiftIso_inv_spot (i) :
    (mapShiftIso A F n).inv.Spot i i (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

variable {A}

@[reassoc] lemma mapIdIso_naturality (f : A ⟶ B) :
    mapMap (𝟭 C) f ≫ B.mapIdIso.hom = A.mapIdIso.hom ≫ f := by
  ext; simp [comp_f]

@[reassoc] lemma mapCompIso_naturality (f : A ⟶ B) :
    mapMap (F ⋙ G) f ≫ (B.mapCompIso F G).hom =
      (A.mapCompIso F G).hom ≫ mapMap G (mapMap F f) := by
  ext; simp [comp_f]

@[reassoc] lemma mapShiftIso_naturality (f : A ⟶ B) :
    mapMap F (shiftMap f n) ≫ (B.mapShiftIso F n).hom =
      (A.mapShiftIso F n).hom ≫ shiftMap (mapMap F f) n := by
  ext; simp [comp_f]

@[reassoc] lemma mapShiftIso_trans {F F' : C ⥤ D} (τ : F ⟶ F') (A : Cell C) :
    (A.shift n).mapTrans τ ≫ (A.mapShiftIso F' n).hom =
      (A.mapShiftIso F n).hom ≫ shiftMap (A.mapTrans τ) n := by
  ext; simp [comp_f, mapTrans_f]

@[reassoc] lemma mapCompIso_whiskerRight {F F' : C ⥤ D} (τ : F ⟶ F') (A : Cell C) :
    A.mapTrans (Functor.whiskerRight τ G) ≫ (A.mapCompIso F' G).hom =
      (A.mapCompIso F G).hom ≫ mapMap G (A.mapTrans τ) := by
  ext i j
  rw [(mapCompIso_hom_spot A F' G j).pre, (mapCompIso_hom_spot A F G i).post]
  simp [mapTrans_f]

@[reassoc] lemma mapCompIso_whiskerLeft {G G' : D ⥤ E} (τ : G ⟶ G') (A : Cell C) :
    A.mapTrans (Functor.whiskerLeft F τ) ≫ (A.mapCompIso F G').hom =
      (A.mapCompIso F G).hom ≫ (A.map F).mapTrans τ := by
  ext i j
  rw [(mapCompIso_hom_spot A F G' j).pre, (mapCompIso_hom_spot A F G i).post]
  simp [mapTrans_f]

end

def mapSingleIso (X : C) : (single X).map F ≅ single (F.obj X) :=
  sameIso _ (fun _ => rfl) (fun _ _ => mapZ_zero _)

@[simp] lemma mapSingleIso_hom_f (X : C) (i j : Unit) :
    (mapSingleIso F X).hom.f i j = of (𝟙 (F.obj X)) := by
  cases i; cases j
  exact delta_self ..

@[simp] lemma mapSingleIso_inv_f (X : C) (i j : Unit) :
    (mapSingleIso F X).inv.f i j = of (𝟙 (F.obj X)) := by
  cases i; cases j
  exact delta_self ..

@[reassoc] lemma mapSingleIso_naturalityZ {X Y : C} (f : X ⟶ℤ Y) :
    mapMap F (singleZ f) ≫ (mapSingleIso F Y).hom =
      (mapSingleIso F X).hom ≫ singleZ (mapZ F f) := by
  ext; simp [comp_f]

@[reassoc] lemma mapSingleIso_naturality {X Y : C} (f : X ⟶ Y) :
    mapMap F (singleMap f) ≫ (mapSingleIso F Y).hom =
      (mapSingleIso F X).hom ≫ singleMap (F.map f) := by
  simpa using mapSingleIso_naturalityZ F (of f)

@[reassoc] lemma mapSingleIso_trans {F G : C ⥤ D} (τ : F ⟶ G) (X : C) :
    (single X).mapTrans τ ≫ (mapSingleIso G X).hom =
      (mapSingleIso F X).hom ≫ singleMap (τ.app X) := by
  ext ⟨⟩ ⟨⟩; simp [comp_f, mapTrans_f]

open Sum (inl inr)
local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

section cone
variable (f : A ⟶ B)

def mapConeIso : (cone f).map F ≅ cone (mapMap F f) where
  hom :=
    { f := Sum.rec (fun i => Sum.rec (delta (A.map F).X i) (fun _ => 0))
        (fun i => Sum.rec (fun _ => 0) (delta (B.map F).X i))
      f_deg := by
        rintro (i|i) (j|j) h <;> simp at h ⊢ <;> simp [ne_of_apply_ne _ h]
      comm := by
        rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type] }
  inv :=
    { f := Sum.rec (fun i => Sum.rec (delta (A.map F).X i) (fun _ => 0))
        (fun i => Sum.rec (fun _ => 0) (delta (B.map F).X i))
      f_deg := by
        rintro (i|i) (j|j) h <;> simp at h ⊢ <;> simp [ne_of_apply_ne _ h]
      comm := by
        rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type] }
  hom_inv_id := by
    ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type] <;>
      obtain rfl | ne := eq_or_ne i j <;> simp_all
  inv_hom_id := by
    ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

@[simp] lemma mapConeIso_hom_f_inl_inl (i j) :
    (mapConeIso F f).hom.f (inl₀ i) (inl₀ j) = delta (A.map F).X i j := rfl
@[simp] lemma mapConeIso_hom_f_inl_inr (i j) :
    (mapConeIso F f).hom.f (inl₀ i) (inr₀ j) = 0 := rfl

@[simp] lemma mapConeIso_hom_f_inr_inl (i j) :
    (mapConeIso F f).hom.f (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma mapConeIso_hom_f_inr_inr (i j) :
    (mapConeIso F f).hom.f (inr₀ i) (inr₀ j) = delta (B.map F).X i j := rfl

@[simp] lemma mapConeIso_inv_f_inl_inl (i j) :
    (mapConeIso F f).inv.f (inl₀ i) (inl₀ j) = delta (A.map F).X i j := rfl
@[simp] lemma mapConeIso_inv_f_inl_inr (i j) :
    (mapConeIso F f).inv.f (inl₀ i) (inr₀ j) = 0 := rfl

@[simp] lemma mapConeIso_inv_f_inr_inl (i j) :
    (mapConeIso F f).inv.f (inr₀ i) (inl₀ j) = 0 := rfl
@[simp] lemma mapConeIso_inv_f_inr_inr (i j) :
    (mapConeIso F f).inv.f (inr₀ i) (inr₀ j) = delta (B.map F).X i j := rfl

lemma mapConeIso_hom_spot_inl (i) :
    (mapConeIso F f).hom.Spot (inl i) (inl i) (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

lemma mapConeIso_hom_spot_inr (i) :
    (mapConeIso F f).hom.Spot (inr i) (inr i) (of (𝟙 (F.obj (B.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

lemma mapConeIso_inv_spot_inl (i) :
    (mapConeIso F f).inv.Spot (inl i) (inl i) (of (𝟙 (F.obj (A.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

lemma mapConeIso_inv_spot_inr (i) :
    (mapConeIso F f).inv.Spot (inr i) (inr i) (of (𝟙 (F.obj (B.X i)))) :=
  ⟨⟨by simp, by rintro (_|_) <;> simp; exact fun h => delta_of_ne _ (Ne.symm h)⟩,
    by rintro (_|_) <;> simp +contextual⟩

@[reassoc] lemma map_inCone :
    mapMap F (inCone f) ≫ (mapConeIso F f).hom = inCone _ := by
  ext i (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

@[reassoc] lemma map_πCone :
    mapMap F (πCone f) ≫ (A.mapShiftIso F 1).hom =
      (mapConeIso F f).hom ≫ πCone _ := by
  ext (i|i) j <;> simp [comp_f, Fintype.sum_sum_type]

@[reassoc] lemma mapConeIso_naturality {A' B' : Cell C}
    (f' : A' ⟶ B') (a : A ⟶ A') (b : B ⟶ B') (h) :
    mapMap F (coneMap f f' a b h) ≫ (mapConeIso F f').hom =
      (mapConeIso F f).hom ≫ coneMap _ _ (mapMap F a) (mapMap F b)
        (by rw [← mapMap_comp, h, mapMap_comp]) := by
  ext (i|i) (j|j) <;> simp [comp_f, Fintype.sum_sum_type]

lemma Hom.Spot.coneMap_inl {A' B' : Cell C} {a : A ⟶ A'}
    (f' : A' ⟶ B') (b : B ⟶ B') (w) {i j x} (h : a.Spot i j x) :
    (Cell.coneMap f f' a b w).Spot (inl i) (inl j) x :=
  ⟨⟨h.eq, by rintro (_|_) <;> simp; exact h.off _⟩,
    by rintro (_|_) <;> simp; exact h.off' _⟩

lemma Hom.Spot.coneMap_inr {A' B' : Cell C} {b : B ⟶ B'}
    (f' : A' ⟶ B') (a : A ⟶ A') (w) {i j x} (h : b.Spot i j x) :
    (Cell.coneMap f f' a b w).Spot (inr i) (inr j) x :=
  ⟨⟨h.eq, by rintro (_|_) <;> simp; exact h.off _⟩,
    by rintro (_|_) <;> simp; exact h.off' _⟩

@[reassoc] lemma mapConeIso_trans {F G : C ⥤ D} (τ : F ⟶ G) :
    (cone f).mapTrans τ ≫ (mapConeIso G f).hom =
      (mapConeIso F f).hom ≫ coneMap _ _ (A.mapTrans τ) (B.mapTrans τ)
        (mapTrans_naturality τ f).symm := by
  ext (i | i)
  · exact (((cone f).mapTrans_spot τ (inl i)).comp (mapConeIso_hom_spot_inl G f i)).compare
      ((mapConeIso_hom_spot_inl F f i).comp
        (Hom.Spot.coneMap_inl _ _ _ (mapTrans_naturality τ f).symm (A.mapTrans_spot τ i)))
      (by simp) _
  · exact (((cone f).mapTrans_spot τ (inr i)).comp (mapConeIso_hom_spot_inr G f i)).compare
      ((mapConeIso_hom_spot_inr F f i).comp
        (Hom.Spot.coneMap_inr _ _ _ (mapTrans_naturality τ f).symm (B.mapTrans_spot τ i)))
      (by simp) _

end cone

section pair
variable {X Y X' Y' : C} (f : Y ⟶ X)

/-- Comparison for the cell of a pair. -/
def mapPairIso : (pair f).map F ≅ pair (F.map f) :=
  mapConeIso F _ ≪≫ coneIso _ _ (mapSingleIso F Y) (mapSingleIso F X)
    (mapSingleIso_naturality F f).symm

lemma mapPairIso_hom :
    (mapPairIso F f).hom =
      (mapConeIso F _).hom ≫ coneMap _ _ (mapSingleIso F Y).hom (mapSingleIso F X).hom
        (mapSingleIso_naturality F f).symm := rfl

@[reassoc] lemma mapPairIso_naturality (f' : Y' ⟶ X') (a : Y ⟶ Y') (b : X ⟶ X') (h) :
    mapMap F (pairMap f f' a b h) ≫ (mapPairIso F f').hom =
      (mapPairIso F f).hom ≫ pairMap _ _ (F.map a) (F.map b)
        (by rw [← F.map_comp, h, F.map_comp]) := by
  rw [mapPairIso_hom, mapPairIso_hom, Category.assoc]
  unfold pairMap
  rw [mapConeIso_naturality_assoc, coneMap_comp, coneMap_comp]
  simp only [mapSingleIso_naturality]

@[reassoc] lemma mapPairIso_trans {F G : C ⥤ D} (τ : F ⟶ G) :
    (pair f).mapTrans τ ≫ (mapPairIso G f).hom =
      (mapPairIso F f).hom ≫ pairMap _ _ (τ.app Y) (τ.app X) (τ.naturality f).symm := by
  rw [mapPairIso_hom, mapPairIso_hom, Category.assoc]
  unfold pairMap
  rw [mapConeIso_trans_assoc, coneMap_comp, coneMap_comp]
  simp only [mapSingleIso_trans]

end pair

end Cell
end OAI.NumberTheory.Transcendence
