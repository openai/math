module

public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tensor

/-!
# Tensor products of cells: shifts and cones

Canonical isomorphisms, including naturality and compatibility between the two.
-/

@[expose] public section
noncomputable section

open CategoryTheory
open FreeAbelianGroup (of)
open Sum (inl inr)

namespace OAI.NumberTheory.Transcendence.Cell
open ZArrow
open Cx (sign)

universe v₁ u₁ v₂ u₂ v₃ u₃
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {E : Type u₃} [Category.{v₃} E] (F : C × D ⥤ E)

section
variable (A : Cell C) (B : Cell D) (s : ℤ)

def tensorShiftLeft :
    tensor F (A.shift s) B ≅ (tensor F A B).shift s :=
  sameIso _ (by simp; intros; omega)
    (by intros; simp [tensor_d, parity, Cx.sign_add, smul_add, ← mul_smul, mul_comm])

def tensorShiftRight :
    tensor F A (B.shift s) ≅ (tensor F A B).shift s :=
  diagIso (Equiv.refl _)
    (fun i => sign (A.deg i.1 * s) • of (𝟙 _))
    (fun i => sign (A.deg i.1 * s) • of (𝟙 _))
    (by simp [add_assoc])
    (by
      rintro ⟨i,j⟩ ⟨k,l⟩
      simp [tensor_d, smul_add]
      congr 1
      · by_cases h : A.deg i = A.deg k + 1
        · rw [h, add_mul, one_mul, Cx.sign_add, mul_comm, mul_smul,
            Cx.sign_smul_sign_smul]
        · simp [A.d_deg _ _ h]
      · obtain rfl|e := eq_or_ne i k
        · exact smul_comm ..
        · simp [e])
    (by intro i; simp; exact Cx.sign_smul_sign_smul ..)
    (by intro i; simp; exact Cx.sign_smul_sign_smul ..)

@[simp] lemma tensorShiftLeft_hom_f :
    (tensorShiftLeft F A B s).hom.f = delta (tensor F A B).X := rfl

lemma tensorShiftLeft_hom_spot (i) :
    (tensorShiftLeft F A B s).hom.Spot i i (of (𝟙 ((tensor F A B).X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

lemma tensorShiftRight_hom_spot (i) :
    (tensorShiftRight F A B s).hom.Spot i i
      (sign (A.deg i.1 * s) • of (𝟙 ((tensor F A B).X i))) := by
  unfold tensorShiftRight
  exact diagIso_hom_spot ..

@[simp] lemma tensorShiftLeft_inv_f :
    (tensorShiftLeft F A B s).inv.f = delta (tensor F A B).X := rfl

lemma tensorShiftLeft_inv_spot (i) :
    (tensorShiftLeft F A B s).inv.Spot i i (of (𝟙 ((tensor F A B).X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

lemma tensorShiftRight_inv_spot (i) :
    (tensorShiftRight F A B s).inv.Spot i i
      (sign (A.deg i.1 * s) • of (𝟙 ((tensor F A B).X i))) := by
  unfold tensorShiftRight
  exact diagIso_inv_spot ..

variable {A B} {A' : Cell C} {B' : Cell D}

@[reassoc] lemma tensorShiftLeft_naturality (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap F (shiftMap f s) g ≫ (tensorShiftLeft F A' B' s).hom =
      (tensorShiftLeft F A B s).hom ≫ shiftMap (tensorMap F f g) s := by
  ext; simp [comp_f]

@[reassoc] lemma tensorShiftRight_naturality (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap F f (shiftMap g s) ≫ (tensorShiftRight F A' B' s).hom =
      (tensorShiftRight F A B s).hom ≫ shiftMap (tensorMap F f g) s := by
  ext i j
  rw [(tensorShiftRight_hom_spot F A' B' s j).pre, (tensorShiftRight_hom_spot F A B s i).post]
  by_cases e : A.deg i.1 = A'.deg j.1
  · simp [e]
  · simp [f.f_deg _ _ e]

end

section
variable (A : Cell C)

/-- Variant splitting a shift into two summands. -/
def shiftAddIso' (m n k : ℤ) (e : m+n=k) :
    A.shift k ≅ (A.shift m).shift n :=
  sameIso _ (by simp [← e, add_assoc]) (by simp [← e, Cx.sign_add, ← mul_smul, mul_comm])

lemma shiftAddIso'_rfl (m n) : A.shiftAddIso' m n _ rfl = A.shiftAddIso m n := rfl

@[simp] lemma shiftAddIso'_hom_f (m n k e) : (A.shiftAddIso' m n k e).hom.f = delta A.X := rfl

lemma shiftAddIso'_hom_spot (m n k e i) :
    (A.shiftAddIso' m n k e).hom.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

lemma shiftAddIso_hom_spot (m n i) :
    (A.shiftAddIso m n).hom.Spot i i (of (𝟙 (A.X i))) :=
  shiftAddIso'_hom_spot A m n _ rfl i

lemma shiftZeroIso_hom_spot (i) :
    A.shiftZeroIso.hom.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

@[simp] lemma shiftAddIso'_inv_f (m n k e) : (A.shiftAddIso' m n k e).inv.f = delta A.X := rfl

lemma shiftAddIso'_inv_spot (m n k e i) :
    (A.shiftAddIso' m n k e).inv.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

lemma shiftAddIso_inv_spot (m n i) :
    (A.shiftAddIso m n).inv.Spot i i (of (𝟙 (A.X i))) :=
  shiftAddIso'_inv_spot A m n _ rfl i

lemma shiftZeroIso_inv_spot (i) :
    A.shiftZeroIso.inv.Spot i i (of (𝟙 (A.X i))) :=
  ⟨⟨by simp, fun _ h => by simp [Ne.symm h]⟩, fun _ h => by simp [h]⟩

lemma Hom.Spot.zsmul {A B : Cell C} {f : A ⟶ B} {i j a} (h : f.Spot i j a) (n : ℤ) :
    (n • f).Spot i j (n • a) where
  eq := by simp [h.eq]
  off x g := by simp [h.off x g]
  off' x g := by simp [h.off' x g]

end

section
variable (A : Cell C) (B : Cell D) (s t : ℤ)

/-- Shift both variables: first take the left shift out, then the right. -/
def tensorShift :
    tensor F (A.shift s) (B.shift t) ≅ (tensor F A B).shift (s+t) :=
  tensorShiftLeft F A (B.shift t) s ≪≫
    shiftIso (tensorShiftRight F A B t) s ≪≫
    ((tensor F A B).shiftAddIso' t s (s+t) (add_comm ..)).symm

lemma tensorShift_hom_spot (i) :
    (tensorShift F A B s t).hom.Spot i i
      (sign (A.deg i.1 * t) • of (𝟙 ((tensor F A B).X i))) :=
  ((tensorShiftLeft_hom_spot F A _ s i).comp
    (((tensorShiftRight_hom_spot F A B t i).shift s).comp
      ((tensor F A B).shiftAddIso'_inv_spot t s _ (add_comm ..) i))).congr (by simp)

lemma tensorShift_inv_spot (i) :
    (tensorShift F A B s t).inv.Spot i i
      (sign (A.deg i.1 * t) • of (𝟙 ((tensor F A B).X i))) :=
  Hom.Spot.inverse (tensorShift_hom_spot ..) _ (by simp) (by simp)

lemma tensorShift_comm :
    sign (s*t) • (tensorShift F A B s t).hom =
      (tensorShiftRight F (A.shift s) B t).hom ≫
        shiftMap (tensorShiftLeft F A B s).hom t ≫
        ((tensor F A B).shiftAddIso s t).inv :=
  Hom.ext fun i =>
    ((tensorShift_hom_spot F A B s t i).zsmul _).compare
      ((tensorShiftRight_hom_spot F (A.shift s) B t i).comp
        (((tensorShiftLeft_hom_spot F A B s i).shift t).comp
          ((tensor F A B).shiftAddIso_inv_spot s t i)))
      (by simp [add_mul, Cx.sign_add, mul_smul]; exact smul_comm ..)

variable {A B} {A' : Cell C} {B' : Cell D}

@[reassoc] lemma tensorShift_naturality (f : A ⟶ A') (g : B ⟶ B') :
    tensorMap F (shiftMap f s) (shiftMap g t) ≫ (tensorShift F A' B' s t).hom =
      (tensorShift F A B s t).hom ≫ shiftMap (tensorMap F f g) _ := by
  ext i j
  rw [(tensorShift_hom_spot F A' B' s t j).pre, (tensorShift_hom_spot F A B s t i).post]
  by_cases e : A.deg i.1 = A'.deg j.1
  · simp [e]
  · simp [f.f_deg _ _ e]

end

/-! ### Tensoring cones -/

variable {A A' A₁ A₁' : Cell C} {B B' B₁ B₁' : Cell D}

local notation "inl₀" => @Sum.inl (no_index _) (no_index _)
local notation "inr₀" => @Sum.inr (no_index _) (no_index _)

section left

-- Index equivalence
def distL (α β γ : Type) : (α × γ ⊕ β × γ) ≃ ((α ⊕ β) × γ) :=
  (Equiv.sumProdDistrib _ _ _).symm

@[local simp] lemma distL_inl {α β γ : Type} (i) :
    distL α β γ (inl₀ i) = (inl i.1, i.2) := rfl
@[local simp] lemma distL_inr {α β γ : Type} (i) :
    distL α β γ (inr₀ i) = (inr i.1, i.2) := rfl

def tensorConeLeft (f : A ⟶ A') (B : Cell D) :
    tensor F (cone f) B ≅ cone (tensorMap F f (𝟙 B)) :=
  Iso.symm <| diagIso (distL ..)
    (Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _)))
    (Sum.rec (fun _ => of (𝟙 _)) (fun _ => of (𝟙 _)))
    (by rintro (_|_) <;> simp; omega)
    (by
      rintro (_|_) (_|_) <;> simp [tensor_d, parity]
      exact add_comm ..)
    (by rintro (_|_) <;> simp) (by rintro (_|_) <;> simp)

lemma tensorConeLeft_inv_spot_inl (f : A ⟶ A') (B : Cell D) (i j) :
    (tensorConeLeft F f B).inv.Spot (inl (i,j)) (inl i, j)
      (of (𝟙 (F.obj (A.X i, B.X j)))) := by
  rw [tensorConeLeft, Iso.symm_inv]
  exact diagIso_hom_spot ..

lemma tensorConeLeft_hom_spot_inl (f : A ⟶ A') (B : Cell D) (i j) :
    (tensorConeLeft F f B).hom.Spot (inl i, j) (inl (i,j))
      (of (𝟙 (F.obj (A.X i, B.X j)))) :=
  Hom.Spot.inverse (e := (tensorConeLeft F f B).symm)
    (tensorConeLeft_inv_spot_inl ..) _ (by simp) (by simp)

lemma tensorConeLeft_inv_spot_inr (f : A ⟶ A') (B : Cell D) (i j) :
    (tensorConeLeft F f B).inv.Spot (inr (i,j)) (inr i, j)
      (of (𝟙 (F.obj (A'.X i, B.X j)))) := by
  rw [tensorConeLeft, Iso.symm_inv]
  exact diagIso_hom_spot ..

lemma tensorConeLeft_hom_spot_inr (f : A ⟶ A') (B : Cell D) (i j) :
    (tensorConeLeft F f B).hom.Spot (inr i, j) (inr (i,j))
      (of (𝟙 (F.obj (A'.X i, B.X j)))) :=
  Hom.Spot.inverse (e := (tensorConeLeft F f B).symm)
    (tensorConeLeft_inv_spot_inr ..) _ (by simp) (by simp)

@[reassoc] lemma tensorConeLeft_inCone (f : A ⟶ A') (B : Cell D) :
    tensorMap F (inCone f) (𝟙 B) ≫ (tensorConeLeft F f B).hom = inCone _ := by
  ext ⟨i,j⟩ (⟨k,l⟩|⟨k,l⟩)
  · rw [(tensorConeLeft_hom_spot_inl F f B k l).pre]; simp
  · rw [(tensorConeLeft_hom_spot_inr F f B k l).pre]; simp [tensorZ_delta]

@[reassoc] lemma tensorConeLeft_πCone (f : A ⟶ A') (B : Cell D) :
    (tensorConeLeft F f B).hom ≫ πCone _ =
      tensorMap F (πCone f) (𝟙 B) ≫ (tensorShiftLeft F A B 1).hom := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [(tensorShiftLeft_hom_spot F A B 1 (k,l)).pre]
  rcases i with i|i
  · rw [(tensorConeLeft_hom_spot_inl F f B i j).post]; simp [tensorZ_delta]
  · rw [(tensorConeLeft_hom_spot_inr F f B i j).post]; simp

@[reassoc] lemma tensorConeLeft_naturality
    (f : A ⟶ A') (f₁ : A₁ ⟶ A₁') (a : A ⟶ A₁) (a' : A' ⟶ A₁') (b : B ⟶ B₁)
    (h : a ≫ f₁ = f ≫ a') :
    tensorMap F (coneMap f f₁ a a' h) b ≫ (tensorConeLeft F f₁ B₁).hom =
      (tensorConeLeft F f B).hom ≫
        coneMap _ _ (tensorMap F a b) (tensorMap F a' b) (by simp [tensorMap_comp_tensorMap,h]) := by
  ext ⟨i,j⟩ (⟨k,l⟩|⟨k,l⟩)
  · rw [(tensorConeLeft_hom_spot_inl F f₁ B₁ k l).pre]
    rcases i with i|i
    · rw [(tensorConeLeft_hom_spot_inl F f B i j).post]; simp
    · rw [(tensorConeLeft_hom_spot_inr F f B i j).post]; simp
  · rw [(tensorConeLeft_hom_spot_inr F f₁ B₁ k l).pre]
    rcases i with i|i
    · rw [(tensorConeLeft_hom_spot_inl F f B i j).post]; simp
    · rw [(tensorConeLeft_hom_spot_inr F f B i j).post]; simp

end left

section right

def distR (α β γ : Type) : (α × β ⊕ α × γ) ≃ (α × (β ⊕ γ)) :=
  (Equiv.prodSumDistrib _ _ _).symm

@[local simp] lemma distR_inl {α β γ : Type} (i) :
    distR α β γ (inl₀ i) = (i.1, inl i.2) := rfl
@[local simp] lemma distR_inr {α β γ : Type} (i) :
    distR α β γ (inr₀ i) = (i.1, inr i.2) := rfl

def tensorConeRight (A : Cell C) (g : B ⟶ B') :
    tensor F A (cone g) ≅ cone (tensorMap F (𝟙 A) g) :=
  Iso.symm <| diagIso (distR ..)
    (Sum.rec (fun i => sign (A.deg i.1) • of (𝟙 _)) (fun _ => of (𝟙 _)))
    (Sum.rec (fun i => sign (A.deg i.1) • of (𝟙 _)) (fun _ => of (𝟙 _)))
    (by rintro (_|_) <;> simp [add_assoc])
    (by
      rintro (⟨i,j⟩|⟨i,j⟩) (⟨k,l⟩|⟨k,l⟩) <;> simp [tensor_d]
      · conv_rhs => rw [add_comm]
        congr 1
        · by_cases h : A.deg i = A.deg k + 1
          · simp [h]
          · simp [A.d_deg _ _ h]
        · obtain rfl|e := eq_or_ne i k
          · rfl
          · simp [e]
      · simp [parity])
    (by rintro (_|_) <;> simp; exact Cx.sign_smul_sign_smul ..)
    (by rintro (_|_) <;> simp; exact Cx.sign_smul_sign_smul ..)

lemma tensorConeRight_inv_spot_inl (A : Cell C) (g : B ⟶ B') (i j) :
    (tensorConeRight F A g).inv.Spot (inl (i,j)) (i, inl j)
      (sign (A.deg i) • of (𝟙 (F.obj (A.X i, B.X j)))) := by
  rw [tensorConeRight, Iso.symm_inv]
  exact diagIso_hom_spot ..

lemma tensorConeRight_hom_spot_inl (A : Cell C) (g : B ⟶ B') (i j) :
    (tensorConeRight F A g).hom.Spot (i, inl j) (inl (i,j))
      (sign (A.deg i) • of (𝟙 (F.obj (A.X i, B.X j)))) :=
  Hom.Spot.inverse (e := (tensorConeRight F A g).symm)
    (tensorConeRight_inv_spot_inl ..) _ (by simp) (by simp)

lemma tensorConeRight_inv_spot_inr (A : Cell C) (g : B ⟶ B') (i j) :
    (tensorConeRight F A g).inv.Spot (inr (i,j)) (i, inr j)
      (of (𝟙 (F.obj (A.X i, B'.X j)))) := by
  rw [tensorConeRight, Iso.symm_inv]
  exact diagIso_hom_spot ..

lemma tensorConeRight_hom_spot_inr (A : Cell C) (g : B ⟶ B') (i j) :
    (tensorConeRight F A g).hom.Spot (i, inr j) (inr (i,j))
      (of (𝟙 (F.obj (A.X i, B'.X j)))) :=
  Hom.Spot.inverse (e := (tensorConeRight F A g).symm)
    (tensorConeRight_inv_spot_inr ..) _ (by simp) (by simp)

@[reassoc] lemma tensorConeRight_inCone (A : Cell C) (g : B ⟶ B') :
    tensorMap F (𝟙 A) (inCone g) ≫ (tensorConeRight F A g).hom = inCone _ := by
  ext ⟨i,j⟩ (⟨k,l⟩|⟨k,l⟩)
  · rw [(tensorConeRight_hom_spot_inl F A g k l).pre]; simp
  · rw [(tensorConeRight_hom_spot_inr F A g k l).pre]; simp [tensorZ_delta]

@[reassoc] lemma tensorConeRight_πCone (A : Cell C) (g : B ⟶ B') :
    (tensorConeRight F A g).hom ≫ πCone _ =
      tensorMap F (𝟙 A) (πCone g) ≫ (tensorShiftRight F A B 1).hom := by
  ext ⟨i,j⟩ ⟨k,l⟩
  rw [(tensorShiftRight_hom_spot F A B 1 (k,l)).pre]
  rcases j with j|j
  · rw [(tensorConeRight_hom_spot_inl F A g i j).post]; simp [tensorZ_delta]
    obtain rfl|e := eq_or_ne i k
    · rfl
    · simp [e]
  · rw [(tensorConeRight_hom_spot_inr F A g i j).post]; simp

@[reassoc] lemma tensorConeRight_naturality
    (g : B ⟶ B') (g₁ : B₁ ⟶ B₁') (a : A ⟶ A₁) (b : B ⟶ B₁) (b' : B' ⟶ B₁')
    (h : b ≫ g₁ = g ≫ b') :
    tensorMap F a (coneMap g g₁ b b' h) ≫ (tensorConeRight F A₁ g₁).hom =
      (tensorConeRight F A g).hom ≫
        coneMap _ _ (tensorMap F a b) (tensorMap F a b') (by simp [tensorMap_comp_tensorMap,h]) := by
  ext ⟨i,j⟩ (⟨k,l⟩|⟨k,l⟩)
  · rw [(tensorConeRight_hom_spot_inl F A₁ g₁ k l).pre]
    rcases j with j|j
    · rw [(tensorConeRight_hom_spot_inl F A g i j).post]; simp
      obtain e|e := eq_or_ne (A.deg i) (A₁.deg k)
      · rw [e]
      · simp [a.f_deg _ _ e]
    · rw [(tensorConeRight_hom_spot_inr F A g i j).post]; simp
  · rw [(tensorConeRight_hom_spot_inr F A₁ g₁ k l).pre]
    rcases j with j|j
    · rw [(tensorConeRight_hom_spot_inl F A g i j).post]; simp
    · rw [(tensorConeRight_hom_spot_inr F A g i j).post]; simp

end right

variable (A B)

lemma tensorShiftLeft_zero :
    (tensorShiftLeft F A B 0).hom ≫ (shiftZeroIso _).hom =
      tensorMap F A.shiftZeroIso.hom (𝟙 B) :=
  Hom.ext fun ⟨i,j⟩ =>
    ((tensorShiftLeft_hom_spot F A B 0 (i,j)).comp
      ((tensor F A B).shiftZeroIso_hom_spot (i,j))).compare
    ((A.shiftZeroIso_hom_spot i).tensorMap F (.id j))
    (by simp [prod_map_id])

lemma tensorShiftLeft_add (s t : ℤ) :
    (tensorShiftLeft F A B (s+t)).hom ≫ (shiftAddIso _ s t).hom =
      tensorMap F (A.shiftAddIso s t).hom (𝟙 B) ≫
        (tensorShiftLeft F (A.shift s) B t).hom ≫
        shiftMap (tensorShiftLeft F A B s).hom t :=
  Hom.ext fun ⟨i,j⟩ =>
    ((tensorShiftLeft_hom_spot F A B _ (i,j)).comp
      ((tensor F A B).shiftAddIso_hom_spot s t _)).compare
    (((A.shiftAddIso_hom_spot s t i).tensorMap F (.id j)).comp
      ((tensorShiftLeft_hom_spot F (A.shift s) B t (i,j)).comp
        ((tensorShiftLeft_hom_spot F A B s _).shift t)))
    (by simp [prod_map_id])

lemma tensorShiftRight_zero :
    (tensorShiftRight F A B 0).hom ≫ (shiftZeroIso _).hom =
      tensorMap F (𝟙 A) B.shiftZeroIso.hom :=
  Hom.ext fun ⟨i,j⟩ =>
    ((tensorShiftRight_hom_spot F A B 0 (i,j)).comp
      ((tensor F A B).shiftZeroIso_hom_spot (i,j))).compare
    ((Hom.Spot.id i).tensorMap F (B.shiftZeroIso_hom_spot j))
    (by simp [prod_map_id])

lemma tensorShiftRight_add (s t : ℤ) :
    (tensorShiftRight F A B (s+t)).hom ≫ (shiftAddIso _ s t).hom =
      tensorMap F (𝟙 A) (B.shiftAddIso s t).hom ≫
        (tensorShiftRight F A (B.shift s) t).hom ≫
        shiftMap (tensorShiftRight F A B s).hom t :=
  Hom.ext fun ⟨i,j⟩ =>
    ((tensorShiftRight_hom_spot F A B _ (i,j)).comp
      ((tensor F A B).shiftAddIso_hom_spot s t _)).compare
    (((Hom.Spot.id i).tensorMap F (B.shiftAddIso_hom_spot s t j)).comp
      ((tensorShiftRight_hom_spot F A (B.shift s) t (i,j)).comp
        ((tensorShiftRight_hom_spot F A B s _).shift t)))
    (by simp [prod_map_id, mul_add, Cx.sign_add, mul_smul])

end OAI.NumberTheory.Transcendence.Cell
