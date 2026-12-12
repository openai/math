module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Ops
public import Mathlib.CategoryTheory.Preadditive.Biproducts

/-! # Explicit binary biproduct of cells -/

@[expose] public section
noncomputable section
open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.Cell

universe v u
variable {C : Type u} [Category.{v} C] (A B D : Cell C)

@[implicit_reducible] def plus : Cell C where
  ι := A.ι ⊕ B.ι
  deg := Sum.rec A.deg B.deg
  X := Sum.rec A.X B.X
  d := Sum.rec
    (fun i => Sum.rec (A.d i) (fun _ => 0))
    (fun i => Sum.rec (fun _ => 0) (B.d i))
  d_deg := by
    rintro (i|i) (j|j) h
    · exact A.d_deg i j h
    · rfl
    · rfl
    · exact B.d_deg i j h
  dd := by rintro (i|i) (j|j) <;> simp [Fintype.sum_sum_type]

local notation "L" => @Sum.inl (no_index _) (no_index _)
local notation "R" => @Sum.inr (no_index _) (no_index _)

@[simp] lemma plus_ι : (A.plus B).ι = (A.ι ⊕ B.ι) := rfl
@[simp] lemma plus_X_inl (i) : (A.plus B).X (L i) = A.X i := rfl
@[simp] lemma plus_X_inr (i) : (A.plus B).X (R i) = B.X i := rfl
@[simp] lemma plus_deg_inl (i) : (A.plus B).deg (L i) = A.deg i := rfl
@[simp] lemma plus_deg_inr (i) : (A.plus B).deg (R i) = B.deg i := rfl
@[simp] lemma plus_d_inl_inl (i j) : (A.plus B).d (L i) (L j) = A.d i j := rfl
@[simp] lemma plus_d_inl_inr (i j) : (A.plus B).d (L i) (R j) = 0 := rfl
@[simp] lemma plus_d_inr_inl (i j) : (A.plus B).d (R i) (L j) = 0 := rfl
@[simp] lemma plus_d_inr_inr (i j) : (A.plus B).d (R i) (R j) = B.d i j := rfl

namespace plus
open ZArrow

variable {A B D}

def lift (f : D ⟶ A) (g : D ⟶ B) : D ⟶ A.plus B where
  f i := Sum.rec (f.f i) (g.f i)
  f_deg := by rintro i (j|j); exact f.f_deg i j; exact g.f_deg i j
  comm := by rintro i (k|k) <;> simp [Fintype.sum_sum_type,f.comm,g.comm]

def desc (f : A ⟶ D) (g : B ⟶ D) : A.plus B ⟶ D where
  f := Sum.rec f.f g.f
  f_deg := by rintro (i|i) j; exact f.f_deg i j; exact g.f_deg i j
  comm := by rintro (i|i) k <;> simp [Fintype.sum_sum_type,f.comm,g.comm]

@[simp] lemma lift_inl (f : D ⟶ A) (g : D ⟶ B) (i j) :
    (lift f g).f i (L j) = f.f i j := rfl
@[simp] lemma desc_inl (f : A ⟶ D) (g : B ⟶ D) (i j) :
    (desc f g).f (L i) j = f.f i j := rfl
@[simp] lemma lift_inr (f : D ⟶ A) (g : D ⟶ B) (i j) :
    (lift f g).f i (R j) = g.f i j := rfl
@[simp] lemma desc_inr (f : A ⟶ D) (g : B ⟶ D) (i j) :
    (desc f g).f (R i) j = g.f i j := rfl

variable (A B)
def inl : A ⟶ A.plus B := lift (𝟙 _) 0
def inr : B ⟶ A.plus B := lift 0 (𝟙 _)
def fst : A.plus B ⟶ A := desc (𝟙 _) 0
def snd : A.plus B ⟶ B := desc 0 (𝟙 _)

@[simp] lemma inl_f_inl (i j) :
    (inl A B).f i (L j) = delta A.X i j := rfl
@[simp] lemma fst_f_inl (i j) :
    (fst A B).f (L i) j = delta A.X i j := rfl

@[simp] lemma inl_f_inr (i j) :
    (inl A B).f i (R j) = 0 := rfl
@[simp] lemma fst_f_inr (i j) :
    (fst A B).f (R i) j = 0 := rfl

@[simp] lemma inr_f_inl (i j) :
    (inr A B).f i (L j) = 0 := rfl
@[simp] lemma snd_f_inl (i j) :
    (snd A B).f (L i) j = 0 := rfl

@[simp] lemma inr_f_inr (i j) :
    (inr A B).f i (R j) = delta B.X i j := rfl
@[simp] lemma snd_f_inr (i j) :
    (snd A B).f (R i) j = delta B.X i j := rfl

variable {A B}

lemma inl_comp_f (f : A.plus B ⟶ D) (i j) :
    (inl A B ≫ f).f i j = f.f (.inl i) j := by
  simp [comp_f,Fintype.sum_sum_type]

lemma comp_fst_f (f : D ⟶ A.plus B) (i j) :
    (f ≫ fst A B).f i j = f.f i (.inl j) := by
  simp [comp_f,Fintype.sum_sum_type]
  exact comp_delta A.X (fun x => f.f i (.inl x)) j

@[reassoc (attr := simp)] lemma inl_desc (f : A ⟶ D) (g : B ⟶ D) :
    inl A B ≫ desc f g = f := by
  ext; rw [inl_comp_f]; rfl

@[reassoc (attr := simp)] lemma lift_fst (f : D ⟶ A) (g : D ⟶ B) :
    lift f g ≫ fst A B = f := by
  ext; rw [comp_fst_f]; rfl

lemma inr_comp_f (f : A.plus B ⟶ D) (i j) :
    (inr A B ≫ f).f i j = f.f (.inr i) j := by
  simp [comp_f,Fintype.sum_sum_type]

lemma comp_snd_f (f : D ⟶ A.plus B) (i j) :
    (f ≫ snd A B).f i j = f.f i (.inr j) := by
  simp [comp_f,Fintype.sum_sum_type]
  exact comp_delta B.X (fun x => f.f i (.inr x)) j

@[reassoc (attr := simp)] lemma inr_desc (f : A ⟶ D) (g : B ⟶ D) :
    inr A B ≫ desc f g = g := by
  ext; rw [inr_comp_f]; rfl

@[reassoc (attr := simp)] lemma lift_snd (f : D ⟶ A) (g : D ⟶ B) :
    lift f g ≫ snd A B = g := by
  ext; rw [comp_snd_f]; rfl

variable (A B)

@[reassoc (attr := simp)] lemma inl_fst : inl A B ≫ fst A B = 𝟙 _ := inl_desc ..

@[reassoc (attr := simp)] lemma inl_snd : inl A B ≫ snd A B = 0 := inl_desc ..

@[reassoc (attr := simp)] lemma inr_fst : inr A B ≫ fst A B = 0 := inr_desc ..

@[reassoc (attr := simp)] lemma inr_snd : inr A B ≫ snd A B = 𝟙 _ := inr_desc ..

variable {A B}

lemma hom_ext {f g : D ⟶ A.plus B}
    (h : f ≫ fst A B = g ≫ fst A B)
    (h' : f ≫ snd A B = g ≫ snd A B) : f = g := by
  ext i (j|j)
  · rw [← comp_fst_f, ← comp_fst_f, h]
  · rw [← comp_snd_f, ← comp_snd_f, h']

lemma hom_ext' {f g : A.plus B ⟶ D}
    (h : inl A B ≫ f = inl A B ≫ g)
    (h' : inr A B ≫ f = inr A B ≫ g) : f = g := by
  ext (i|i) j
  · rw [← inl_comp_f, ← inl_comp_f, h]
  · rw [← inr_comp_f, ← inr_comp_f, h']

variable (A B)

lemma total :
    fst A B ≫ inl A B + snd A B ≫ inr A B = 𝟙 (A.plus B) := by
  apply hom_ext <;> simp [Preadditive.add_comp]

@[implicit_reducible] def bicone : BinaryBicone A B where
  pt := A.plus B
  fst := fst ..
  snd := snd ..
  inl := inl ..
  inr := inr ..
  inl_fst := inl_fst ..
  inl_snd := inl_snd ..
  inr_fst := inr_fst ..
  inr_snd := inr_snd ..

def isBilimit : (bicone A B).IsBilimit :=
  isBinaryBilimitOfTotal _ (total ..)

end plus

instance : HasBinaryBiproducts (Cell C) :=
  ⟨fun _ _ => hasBinaryBiproduct_of_total (plus.bicone ..) (plus.total ..)⟩

end OAI.NumberTheory.Transcendence.Cell
