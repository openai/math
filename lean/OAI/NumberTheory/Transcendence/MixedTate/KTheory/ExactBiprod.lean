module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Binary biproducts with specified apex

For the strict functoriality needed in our K theory, we often carry along
witnesses of a biproduct structure on an already given triple of objects,
rather than introducing a chosen biproduct and isomorphisms. This is just
the elementary equations formulation of the bilimit property in a
preadditive category (`toBicone`, `isBilimit`).
-/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

variable {C : Type*} [Category* C] [Preadditive C]

/-- Binary biproduct of X and Y, with apex Z. -/
@[ext]
structure BiprodData (X Y Z : C) where
  inl : X ⟶ Z
  inr : Y ⟶ Z
  fst : Z ⟶ X
  snd : Z ⟶ Y
  inl_fst : inl ≫ fst = 𝟙 X
  inl_snd : inl ≫ snd = 0
  inr_fst : inr ≫ fst = 0
  inr_snd : inr ≫ snd = 𝟙 Y
  total : fst ≫ inl + snd ≫ inr = 𝟙 Z

namespace BiprodData

attribute [reassoc (attr := simp)] inl_fst inl_snd inr_fst inr_snd

variable {X Y Z : C} (b : BiprodData X Y Z)

def toBicone : BinaryBicone X Y :=
  ⟨Z, b.fst, b.snd, b.inl, b.inr, b.inl_fst, b.inl_snd, b.inr_fst, b.inr_snd⟩

def isBilimit : b.toBicone.IsBilimit :=
  isBinaryBilimitOfTotal _ b.total

def ofIsBilimit (s : BinaryBicone X Y) (i : s.IsBilimit) : BiprodData X Y s.pt :=
  ⟨s.inl, s.inr, s.fst, s.snd, s.inl_fst, s.inl_snd, s.inr_fst, s.inr_snd, IsBilimit.binary_total i⟩

include b in
theorem hasBinaryBiproduct : HasBinaryBiproduct X Y :=
  .mk ⟨_, b.isBilimit⟩

/-- The library-chosen biproduct. -/
def std (X Y : C) [HasBinaryBiproduct X Y] : BiprodData X Y (X ⊞ Y) :=
  ⟨biprod.inl, biprod.inr, biprod.fst, biprod.snd, biprod.inl_fst, biprod.inl_snd,
    biprod.inr_fst, biprod.inr_snd, biprod.total⟩

variable {T : C}

def lift (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ Z :=
  f ≫ b.inl + g ≫ b.inr

def desc (f : X ⟶ T) (g : Y ⟶ T) : Z ⟶ T :=
  b.fst ≫ f + b.snd ≫ g

@[reassoc (attr := simp)]
lemma lift_fst (f : T ⟶ X) (g : T ⟶ Y) :
    b.lift f g ≫ b.fst = f := by simp [lift]

@[reassoc (attr := simp)]
lemma lift_snd (f : T ⟶ X) (g : T ⟶ Y) :
    b.lift f g ≫ b.snd = g := by simp [lift]

@[reassoc (attr := simp)]
lemma inl_desc (f : X ⟶ T) (g : Y ⟶ T) :
    b.inl ≫ b.desc f g = f := by simp [desc]

@[reassoc (attr := simp)]
lemma inr_desc (f : X ⟶ T) (g : Y ⟶ T) :
    b.inr ≫ b.desc f g = g := by simp [desc]

@[reassoc (attr := simp)]
lemma lift_desc {U : C} (f : T ⟶ X) (g : T ⟶ Y) (f' : X ⟶ U) (g' : Y ⟶ U) :
    b.lift f g ≫ b.desc f' g' = f ≫ f' + g ≫ g' := by simp [lift]

@[simp] lemma lift_eta (f : T ⟶ Z) :
    b.lift (f ≫ b.fst) (f ≫ b.snd) = f := by
  rw [lift, Category.assoc, Category.assoc, ← Preadditive.comp_add, total, Category.comp_id]

@[simp] lemma desc_eta (f : Z ⟶ T) :
    b.desc (b.inl ≫ f) (b.inr ≫ f) = f := by
  rw [desc, ← Category.assoc, ← Category.assoc, ← Preadditive.add_comp, total, Category.id_comp]

lemma ext_to {f g : T ⟶ Z} (h : f ≫ b.fst = g ≫ b.fst)
    (k : f ≫ b.snd = g ≫ b.snd) : f = g := by
  rw [← b.lift_eta f, h, k, b.lift_eta]

lemma ext_from {f g : Z ⟶ T} (h : b.inl ≫ f = b.inl ≫ g)
    (k : b.inr ≫ f = b.inr ≫ g) : f = g := by
  rw [← b.desc_eta f, h, k, b.desc_eta]

variable {X' Y' Z' : C} (b' : BiprodData X' Y' Z') (f : X ⟶ X') (g : Y ⟶ Y')

def map : Z ⟶ Z' :=
  b'.lift (b.fst ≫ f) (b.snd ≫ g)

@[reassoc (attr := simp)]
lemma map_fst : b.map b' f g ≫ b'.fst = b.fst ≫ f := by simp [map]

@[reassoc (attr := simp)]
lemma map_snd : b.map b' f g ≫ b'.snd = b.snd ≫ g := by simp [map]

@[reassoc (attr := simp)]
lemma inl_map : b.inl ≫ b.map b' f g = f ≫ b'.inl := by
  apply b'.ext_to <;> simp

@[reassoc (attr := simp)]
lemma inr_map : b.inr ≫ b.map b' f g = g ≫ b'.inr := by
  apply b'.ext_to <;> simp

@[simp] lemma map_id : b.map b (𝟙 X) (𝟙 Y) = 𝟙 Z := by apply b.ext_to <;> simp

@[reassoc]
lemma map_comp {X'' Y'' Z'' : C} (b'' : BiprodData X'' Y'' Z'')
    (f' : X' ⟶ X'') (g' : Y' ⟶ Y'') :
    b.map b' f g ≫ b'.map b'' f' g' = b.map b'' (f ≫ f') (g ≫ g') := by
  apply b''.ext_to <;> simp

@[simps]
def mapIso (e : X ≅ X') (e' : Y ≅ Y') : Z ≅ Z' where
  hom := b.map b' e.hom e'.hom
  inv := b'.map b e.inv e'.inv
  hom_inv_id := by simp [map_comp]
  inv_hom_id := by simp [map_comp]

instance [IsIso f] [IsIso g] : IsIso (b.map b' f g) :=
  (b.mapIso b' (asIso f) (asIso g)).isIso_hom

def iso (b' : BiprodData X Y Z') : Z ≅ Z' :=
  b.mapIso b' (.refl _) (.refl _)

@[simp] lemma iso_hom (b' : BiprodData X Y Z') :
    (b.iso b').hom = b.map b' (𝟙 X) (𝟙 Y) := rfl

@[simp] lemma iso_inv (b' : BiprodData X Y Z') :
    (b.iso b').inv = b'.map b (𝟙 X) (𝟙 Y) := rfl

/-- Swap summands. -/
@[simps -isSimp]
def swap : BiprodData Y X Z :=
  ⟨b.inr, b.inl, b.snd, b.fst, b.inr_snd, b.inr_fst, b.inl_snd, b.inl_fst,
    by rw [add_comm, b.total]⟩

/-- E.g. adding a zero summand on the right. -/
@[simps -isSimp]
def ofIsZero (X : C) (h : IsZero Y) : BiprodData X Y X :=
  ⟨𝟙 X, 0, 𝟙 X, 0, by simp, by simp, by simp, h.eq_of_src _ _, by simp⟩

variable {D : Type*} [Category* D] [Preadditive D]
variable (F : C ⥤ D) [F.Additive]

@[simps -isSimp]
def push : BiprodData (F.obj X) (F.obj Y) (F.obj Z) :=
  ⟨F.map b.inl, F.map b.inr, F.map b.fst, F.map b.snd,
   by rw [← F.map_comp, inl_fst, F.map_id],
   by rw [← F.map_comp, inl_snd, F.map_zero],
   by rw [← F.map_comp, inr_fst, F.map_zero],
   by rw [← F.map_comp, inr_snd, F.map_id],
   by rw [← F.map_comp, ← F.map_comp, ← F.map_add, total, F.map_id]⟩

lemma push_lift (i : T ⟶ X) (j : T ⟶ Y) :
    (b.push F).lift (F.map i) (F.map j) = F.map (b.lift i j) := by simp [push, lift]

lemma push_desc (i : X ⟶ T) (j : Y ⟶ T) :
    (b.push F).desc (F.map i) (F.map j) = F.map (b.desc i j) := by simp [push, desc]

lemma push_map :
    (b.push F).map (b'.push F) (F.map f) (F.map g) = F.map (b.map b' f g) := by
  simp [map, push, lift]

section Pull

variable [F.Full] [F.Faithful]
  (s : BiprodData (F.obj X) (F.obj Y) (F.obj Z))

def pull : BiprodData X Y Z where
  inl := F.preimage s.inl
  inr := F.preimage s.inr
  fst := F.preimage s.fst
  snd := F.preimage s.snd
  inl_fst := F.map_injective (by simp)
  inr_fst := F.map_injective (by simp)
  inl_snd := F.map_injective (by simp)
  inr_snd := F.map_injective (by simp)
  total := F.map_injective (by simp [total])

@[simp] lemma push_pull : (s.pull F).push F = s := by ext <;> simp [push, pull]
@[simp] lemma pull_push : (b.push F).pull F = b := by ext <;> simp [push, pull]

end Pull

/-- Change of apex by an isomorphism. -/
@[simps -isSimp]
def change (e : Z ≅ T) : BiprodData X Y T where
  inl := b.inl ≫ e.hom
  inr := b.inr ≫ e.hom
  fst := e.inv ≫ b.fst
  snd := e.inv ≫ b.snd
  inl_fst := by simp
  inl_snd := by simp
  inr_fst := by simp
  inr_snd := by simp
  total := by
    simpa using congrArg (fun t => e.inv ≫ t ≫ e.hom) b.total

end BiprodData

variable {J : Type*} [Category* J]

/-- Evaluate biproduct data in a functor category. -/
def BiprodData.app {X Y Z : J ⥤ C} (b : BiprodData X Y Z) (j : J) :
    BiprodData (X.obj j) (Y.obj j) (Z.obj j) :=
  b.push ((evaluation J C).obj j)

lemma BiprodData.app_map {X Y Z : J ⥤ C} (b : BiprodData X Y Z) {i j : J} (f : i ⟶ j) :
    (b.app i).map (b.app j) (X.map f) (Y.map f) = Z.map f := by
  apply (b.app j).ext_to
  · rw [BiprodData.map_fst]
    exact (b.fst.naturality f).symm
  · rw [BiprodData.map_snd]
    exact (b.snd.naturality f).symm

section

variable (X Y : J ⥤ C) {Z : J → C}
  (b : (j : J) → BiprodData (X.obj j) (Y.obj j) (Z j))

/-- Pointwise biproduct functor. -/
@[simps -isSimp]
def pointwiseSum : J ⥤ C where
  obj := Z
  map f := (b _).map (b _) (X.map f) (Y.map f)
  map_id _ := by simp
  map_comp _ _ := by simp [BiprodData.map_comp]

def pointwiseSumData : BiprodData X Y (pointwiseSum X Y b) where
  inl :=
    { app := fun j => (b j).inl
      naturality := fun _ _ _ => (BiprodData.inl_map ..).symm }
  inr :=
    { app := fun j => (b j).inr
      naturality := fun _ _ _ => (BiprodData.inr_map ..).symm }
  fst :=
    { app := fun j => (b j).fst
      naturality := fun _ _ _ => BiprodData.map_fst .. }
  snd :=
    { app := fun j => (b j).snd
      naturality := fun _ _ _ => BiprodData.map_snd .. }
  inl_fst := by ext j; exact (b j).inl_fst
  inl_snd := by ext j; exact (b j).inl_snd
  inr_fst := by ext j; exact (b j).inr_fst
  inr_snd := by ext j; exact (b j).inr_snd
  total := by ext j; exact (b j).total

end

variable [HasBinaryBiproducts C]

def stdSum (X Y : J ⥤ C) : J ⥤ C :=
  pointwiseSum X Y (fun _ => BiprodData.std ..)

def stdSumData (X Y : J ⥤ C) : BiprodData X Y (stdSum X Y) :=
  pointwiseSumData X Y (fun _ => BiprodData.std ..)

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
