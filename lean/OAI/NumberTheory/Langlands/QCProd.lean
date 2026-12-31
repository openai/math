module

public import OAI.NumberTheory.Langlands.AG.QC.Basic
public import Mathlib.LinearAlgebra.Prod

/-! # Binary direct sums of QC modules, pointwise as products -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands

section
variable {R S : Type} [CommRing R] [CommRing S] {σ : R →+* S}
    {M₁ M₂ N₁ N₂ : Type}
    [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂]
    [AddCommGroup N₁] [Module S N₁] [AddCommGroup N₂] [Module S N₂]

def prodMapSL (f₁ : M₁ →ₛₗ[σ] N₁) (f₂ : M₂ →ₛₗ[σ] N₂) :
    (M₁ × M₂) →ₛₗ[σ] (N₁ × N₂) where
  toFun p := (f₁ p.1,f₂ p.2)
  map_add' := by intros; ext <;> simp
  map_smul' := by intros; ext <;> simp

@[simp] lemma prodMapSL_apply (f₁ : M₁ →ₛₗ[σ] N₁) (f₂ : M₂ →ₛₗ[σ] N₂)
    (p) : prodMapSL f₁ f₂ p = (f₁ p.1,f₂ p.2) := rfl

lemma IsBC.prodMapSL
    {f₁ : M₁ →ₛₗ[σ] N₁} {f₂ : M₂ →ₛₗ[σ] N₂} (h₁ : IsBC f₁) (h₂ : IsBC f₂) :
    IsBC (prodMapSL f₁ f₂) := by
  intro Q _ _ g
  obtain ⟨l,hl,ul⟩ := h₁ (g.comp (LinearMap.inl R M₁ M₂))
  obtain ⟨r,hr,ur⟩ := h₂ (g.comp (LinearMap.inr R M₁ M₂))
  refine ⟨l.coprod r, ?_, ?_⟩
  · rintro ⟨x,y⟩
    change l (f₁ x) + r (f₂ y) = g _
    rw [hl,hr,LinearMap.comp_apply,LinearMap.comp_apply,← map_add]
    simp
  · intro t ht
    apply LinearMap.prod_ext
    · simp
      apply ul
      intro x
      simpa using ht (x,0)
    · simp
      apply ur
      intro y
      simpa using ht (0,y)

end
namespace AG.QC

variable {k : Type} [CommRing k] {X : Space k}
  {A B : CommAlgCat.{0} k} {x : X A} {y : X B}

@[instance_reducible]
def prod (M N : QC X) : QC X where
  obj {A} x := ModuleCat.of A (M.obj x × N.obj x)
  map φ h p := (M.map φ h p.1,N.map φ h p.2)
  map_add' := by intros; apply Prod.ext <;> simp
  map_smul' := by intros; apply Prod.ext <;> simp
  map_id := by simp
  map_map := by simp
  isBC' φ h := (M.isBC φ h).prodMapSL (N.isBC φ h)

variable (M N : QC X)

@[simp] lemma prod_map (φ : A ⟶ B) (h : X.map φ x = y) (p : (prod M N).obj x) :
    (prod M N).map φ h p = (M.map φ h p.1,N.map φ h p.2) := rfl

def fst : prod M N ⟶ M :=
  Hom.mk' (fun _ => LinearMap.fst ..) (fun _ _ _ => rfl)
def snd : prod M N ⟶ N :=
  Hom.mk' (fun _ => LinearMap.snd ..) (fun _ _ _ => rfl)
def inl : M ⟶ prod M N :=
  Hom.mk' (fun _ => LinearMap.inl ..) (fun φ h _ => Prod.ext rfl (N.map_zero' φ h).symm)
def inr : N ⟶ prod M N :=
  Hom.mk' (fun _ => LinearMap.inr ..) (fun φ h _ => Prod.ext (M.map_zero' φ h).symm rfl)

@[simp] lemma fst_app (p) : (fst M N).app x p = p.1 := rfl
@[simp] lemma snd_app (p) : (snd M N).app x p = p.2 := rfl
@[simp] lemma inl_app (p) : (inl M N).app x p = (p,0) := rfl
@[simp] lemma inr_app (p) : (inr M N).app x p = (0,p) := rfl

variable {M N} {P Q : QC X}

def pair (f : P ⟶ M) (g : P ⟶ N) : P ⟶ prod M N :=
  Hom.mk' (fun x => (f.appL x).prod (g.appL x))
    (fun φ h p => Prod.ext (f.naturality φ h p) (g.naturality φ h p))

def copair (f : M ⟶ P) (g : N ⟶ P) : prod M N ⟶ P :=
  Hom.mk' (fun x => (f.appL x).coprod (g.appL x))
    fun φ h p =>
      (congrArg₂ (· + ·) (f.naturality φ h p.1) (g.naturality φ h p.2)).trans
        (P.map_add' φ h _ _).symm

def prodHom (f : M ⟶ P) (g : N ⟶ Q) : prod M N ⟶ prod P Q :=
  pair (fst .. ≫ f) (snd .. ≫ g)

@[simp] lemma pair_app (f : P ⟶ M) (g : P ⟶ N) (p) :
    (pair f g).app x p = (f.app x p,g.app x p) := rfl
@[simp] lemma copair_app (f : M ⟶ P) (g : N ⟶ P) (p) :
    (copair f g).app x p = f.app x p.1 + g.app x p.2 := rfl
@[simp] lemma prodHom_app (f : M ⟶ P) (g : N ⟶ Q) (p) :
    (prodHom f g).app x p = (f.app x p.1,g.app x p.2) := rfl

@[simp] lemma pair_fst (f : P ⟶ M) (g : P ⟶ N) : pair f g ≫ fst M N = f := rfl
@[simp] lemma pair_snd (f : P ⟶ M) (g : P ⟶ N) : pair f g ≫ snd M N = g := rfl
@[simp] lemma inl_copair (f : M ⟶ P) (g : N ⟶ P) : inl M N ≫ copair f g = f := by
  ext; simp
@[simp] lemma inr_copair (f : M ⟶ P) (g : N ⟶ P) : inr M N ≫ copair f g = g := by
  ext; simp

end AG.QC
end OAI.NumberTheory.Langlands
