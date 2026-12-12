module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-! # Linear API for singular cohomology of cells

For cohomology with coefficients in (the left module of) a ring:
* `Cell.pullS`: pullback for cell morphisms.
* `Cell.natS`: pullback for natural transformations of diagrams.
* `Cell.mapS`: compatibility with `Cell.map`.
* `Cell.postS`: change of coefficients (also for arbitrary coefficients).

For `mapS` interaction with composites, consider:


(unblocks unification at instance transparency).
-/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {X Y Z : Cell C} {F G H : C ⥤ TopCat.{0}}

section
variable (F) (R : Type) [Ring R] (i : ℤ)

/-- Pullback in singular cohomology for a cell morphism. -/
def pullS (f : X ⟶ Y) : Y.HS F R i →ₗ[R] X.HS F R i :=
  (pull _ f).HLinear (pull_linear _ _ f) i

lemma pullS_apply (f : X ⟶ Y) (x : Y.HS F R i) :
    pullS F R i f x = (pull (via F R) f).H i x := rfl

@[simp] lemma pullS_id : pullS F R i (𝟙 X) = LinearMap.id := by
  ext; simp [pullS_apply]

@[simp] lemma pullS_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullS F R i (f ≫ g) = pullS F R i f ∘ₗ pullS F R i g := by
  ext; simp [pullS_apply]

lemma pullS_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : Z.HS F R i) :
    pullS F R i (f ≫ g) x = pullS F R i f (pullS F R i g x) := by rw [pullS_comp]; rfl

@[simp] lemma pullS_zero : pullS F R i (0 : X ⟶ Y) = 0 := by ext; simp [pullS_apply]

@[simp] lemma pullS_add (f g : X ⟶ Y) :
    pullS F R i (f + g) = pullS F R i f + pullS F R i g := by ext; simp [pullS_apply]

def pullSAdd : (X ⟶ Y) →+ (Y.HS F R i →ₗ[R] X.HS F R i) where
  toFun := pullS F R i
  map_zero' := pullS_zero ..
  map_add' := pullS_add F R i

@[simp] lemma pullSAdd_apply (f : X ⟶ Y) :
    pullSAdd F R i f = pullS F R i f := rfl

@[simp] lemma pullS_neg (f : X ⟶ Y) : pullS F R i (-f) = -pullS F R i f :=
  map_neg (pullSAdd ..) _

@[simp] lemma pullS_sub (f g : X ⟶ Y) :
    pullS F R i (f - g) = pullS F R i f - pullS F R i g :=
  map_sub (pullSAdd ..) _ _

lemma pullS_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    pullS F R i (∑ k ∈ s, f k) = ∑ k ∈ s, pullS F R i (f k) :=
  map_sum (pullSAdd ..) _ _

def pullSIso (e : X ≅ Y) : Y.HS F R i ≃ₗ[R] X.HS F R i :=
  .ofLinearMap (pullS F R i e.hom) (pullS F R i e.inv)
    (by rw [← pullS_comp, e.hom_inv_id, pullS_id])
    (by rw [← pullS_comp, e.inv_hom_id, pullS_id])

@[simp] lemma pullSIso_apply (e : X ≅ Y) (y : Y.HS F R i) :
    pullSIso F R i e y = pullS F R i e.hom y := rfl

@[simp] lemma pullSIso_symm_apply (e : X ≅ Y) (x : X.HS F R i) :
    (pullSIso F R i e).symm x = pullS F R i e.inv x := rfl

lemma pullS_bijective_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (pullS F R i f) :=
  (pullSIso F R i (asIso f)).bijective

end

section
variable (X) (R : Type) [Ring R] (i : ℤ)

/-- Pullback for a natural transformation of diagrams of spaces. -/
def natS (f : F ⟶ G) : X.HS G R i →ₗ[R] X.HS F R i :=
  (X.cohNat (viaPull R f)).HLinear (cohNat_linear (viaPull_linear _ f)) i

lemma natS_apply (f : F ⟶ G) (x : X.HS G R i) :
    X.natS R i f x = (X.cohNat (viaPull R f)).H i x := rfl

lemma natS_congr {f g : F ⟶ G} (h : ∀ k, f.app (X.X k) = g.app (X.X k)) :
    X.natS R i f = X.natS R i g := by
  have : X.cohNat (viaPull R f) = X.cohNat (viaPull R g) :=
    X.cohNat_congr fun k ↦ congrArg (fun m => Betti.pull R (TopCat.Hom.hom m)) (h k)
  ext x
  rw [natS_apply, natS_apply, this]

@[simp] lemma natS_id : X.natS R i (𝟙 F) = LinearMap.id := by
  ext x; simp only [natS_apply, viaPull_id, cohNat_id, Cx.Hom.id_H]; rfl

@[simp] lemma natS_comp (f : F ⟶ G) (g : G ⟶ H) :
    X.natS R i (f ≫ g) = X.natS R i f ∘ₗ X.natS R i g := by
  ext x
  rw [LinearMap.comp_apply, natS_apply, natS_apply, natS_apply,
    viaPull_comp, cohNat_comp, Cx.Hom.comp_H]; rfl

lemma natS_comp_apply (f : F ⟶ G) (g : G ⟶ H) (x : X.HS H R i) :
    X.natS R i (f ≫ g) x = X.natS R i f (X.natS R i g x) := by rw [natS_comp]; rfl

def natSIso (e : F ≅ G) : X.HS G R i ≃ₗ[R] X.HS F R i :=
  .ofLinearMap (X.natS R i e.hom) (X.natS R i e.inv)
    (by rw [← natS_comp, e.hom_inv_id, natS_id])
    (by rw [← natS_comp, e.inv_hom_id, natS_id])

@[simp] lemma natSIso_apply (e : F ≅ G) (x : X.HS G R i) :
    X.natSIso R i e x = X.natS R i e.hom x := rfl

@[simp] lemma natSIso_symm_apply (e : F ≅ G) (x : X.HS F R i) :
    (X.natSIso R i e).symm x = X.natS R i e.inv x := rfl

lemma natS_bijective_of_isIso (f : F ⟶ G) [IsIso f] :
    Function.Bijective (X.natS R i f) :=
  (X.natSIso R i (asIso f)).bijective

variable {X}

lemma pullS_natS (f : X ⟶ Y) (g : F ⟶ G) (x : Y.HS G R i) :
    pullS F R i f (Y.natS R i g x) = X.natS R i g (pullS G R i f x) := by
  rw [natS_apply, natS_apply, pullS_apply, pullS_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, cohNat_naturality]

end

section
variable (X F) (i : ℤ) {A B B' : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']

/-- Change coefficients in singular cohomology. -/
def postS (a : A →+ B) : X.HS F A i →+ X.HS F B i :=
  (X.cohNat (viaPost F a)).H i

lemma postS_apply (a : A →+ B) (x : X.HS F A i) :
    X.postS F i a x = (X.cohNat (viaPost F a)).H i x := rfl

@[simp] lemma postS_id : X.postS F i (AddMonoidHom.id A) = AddMonoidHom.id _ := by
  rw [postS, viaPost_id, cohNat_id, Cx.Hom.id_H]

@[simp] lemma postS_comp (b : B →+ B') (a : A →+ B) :
    X.postS F i (b.comp a) = (X.postS F i b).comp (X.postS F i a) := by
  rw [postS, viaPost_comp, cohNat_comp, Cx.Hom.comp_H]; rfl

lemma postS_comp_apply (b : B →+ B') (a : A →+ B) (x) :
    X.postS F i (b.comp a) x = X.postS F i b (X.postS F i a x) := by rw [postS_comp]; rfl

@[simp] lemma postS_zero : X.postS F i (0 : A →+ B) = 0 := by
  rw [postS, viaPost_zero, cohNat_zero, Cx.Hom.zero_H]

@[simp] lemma postS_add (a b : A →+ B) :
    X.postS F i (a + b) = X.postS F i a + X.postS F i b := by
  rw [postS, viaPost_add, cohNat_add, Cx.Hom.add_H]; rfl

def postSAdd : (A →+ B) →+ (X.HS F A i →+ X.HS F B i) where
  toFun := X.postS F i
  map_zero' := postS_zero ..
  map_add' := postS_add _ _ _

@[simp] lemma postSAdd_apply (a : A →+ B) :
    X.postSAdd F i a = X.postS F i a := rfl

@[simp] lemma postS_neg (a : A →+ B) : X.postS F i (-a) = -X.postS F i a :=
  map_neg (postSAdd ..) _

@[simp] lemma postS_sub (a b : A →+ B) :
    X.postS F i (a - b) = X.postS F i a - X.postS F i b :=
  map_sub (postSAdd ..) _ _

variable {R S : Type*} [Ring R] [Ring S]

lemma postS_semilinear [Module R A] [Module S B]
    (a : A →+ B) (σ : R →+* S) (h : ∀ (r : R) x, a (r • x) = σ r • a x)
    (r : R) (x : X.HS F A i) :
    X.postS F i a (r • x) = σ r • X.postS F i a x :=
  (cohNat_semilinear (viaPost_semilinear F a σ h)).H_smul r x

lemma postS_linear [Module R A] [Module R B]
    (a : A →+ B) (h : ∀ (r : R) x, a (r • x) = r • a x)
    (r : R) (x : X.HS F A i) :
    X.postS F i a (r • x) = r • X.postS F i a x :=
  X.postS_semilinear F i a (.id _) h r x

@[simp] lemma postS_smulMap [Module R A] (r : R) (x : X.HS F A i) :
    X.postS F i (DistribSMul.toAddMonoidHom A r) x = r • x :=
  Cx.smulMap_H_apply (X := X.CS F A) r x

def postSLinear [Module R A] [Module S B] {σ : R →+* S}
    (a : A →ₛₗ[σ] B) : X.HS F A i →ₛₗ[σ] X.HS F B i where
  __ := X.postS F i a.toAddMonoidHom
  map_smul' := X.postS_semilinear F i _ σ (map_smulₛₗ a)

@[simp] lemma postSLinear_apply [Module R A] [Module S B] {σ : R →+* S}
    (a : A →ₛₗ[σ] B) (x : X.HS F A i) :
    X.postSLinear F i a x = X.postS F i a.toAddMonoidHom x := rfl

end

section
variable (X F) (i : ℤ) {R S : Type} [Ring R] [Ring S]

/-- Change coefficients along a ring hom. -/
def coeffS (σ : R →+* S) : X.HS F R i →ₛₗ[σ] X.HS F S i where
  __ := X.postS F i σ.toAddMonoidHom
  map_smul' := X.postS_semilinear F i _ σ (map_mul σ)

@[simp] lemma coeffS_apply (σ : R →+* S) (x : X.HS F R i) :
    X.coeffS F i σ x = X.postS F i σ.toAddMonoidHom x := rfl

variable {F}

lemma postS_natS (a : R →+ S) (f : F ⟶ G) (x : X.HS G R i) :
    X.postS F i a (X.natS R i f x) = X.natS S i f (X.postS G i a x) := by
  rw [postS_apply, postS_apply, natS_apply, natS_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← cohNat_comp, ← cohNat_comp, viaPost_viaPull]

variable {X} (F)

lemma postS_pullS (a : R →+ S) (f : X ⟶ Y) (x : Y.HS F R i) :
    X.postS F i a (pullS F R i f x) = pullS F S i f (Y.postS F i a x) := by
  rw [postS_apply, postS_apply, pullS_apply, pullS_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, cohNat_naturality]

end

section


variable (X) (K : C ⥤ D) (L : D ⥤ TopCat.{0}) (R : Type) [Ring R] (i : ℤ)

def ofCxIso {A B : Cx} [A.Scalar R] [B.Scalar R]
    (e : A ≅ B) (he : e.hom.Linear R) : A.H i ≃ₗ[R] B.H i where
  __ := e.hom.HLinear he i
  invFun := e.inv.H i
  left_inv x := by
    change e.inv.H i (e.hom.H i x) = x
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, e.hom_inv_id, Cx.id_H]; rfl
  right_inv x := by
    change e.hom.H i (e.inv.H i x) = x
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, e.inv_hom_id, Cx.id_H]; rfl

def mapS : (X.map K).HS L R i ≃ₗ[R] X.HS (K ⋙ L) R i :=
  ofCxIso R i (X.cohMapIso K (via L R)) (X.cohMapIso_linear K (via L R) R)

lemma mapS_apply (x) : X.mapS K L R i x = (X.cohMapIso K (via L R)).hom.H i x := rfl

lemma mapS_symm_apply (x) :
    (X.mapS K L R i).symm x = (X.cohMapIso K (via L R)).inv.H i x := rfl

variable {X}

lemma mapS_pullS (f : X ⟶ Y) (x) :
    X.mapS K L R i (pullS L R i (mapMap K f) x) =
      pullS (K ⋙ L) R i f (Y.mapS K L R i x) := by
  rw [mapS_apply, pullS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.comp_H, cohMapIso_naturality, Cx.comp_H]; rfl

variable (X)

lemma mapS_postS (S : Type) [Ring S] (a : R →+ S) (x) :
    X.mapS K L S i ((X.map K).postS L i a x) =
      X.postS (K ⋙ L) i a (X.mapS K L R i x) := by
  rw [mapS_apply, postS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, cohMapIso_nat, Cx.Hom.comp_H]; rfl

open CategoryTheory.Functor
variable {L}

lemma mapS_natS {L' : D ⥤ TopCat.{0}} (f : L ⟶ L') (x) :
    X.mapS K L R i ((X.map K).natS R i f x) =
      X.natS R i (whiskerLeft K f) (X.mapS K L' R i x) := by
  rw [mapS_apply, natS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, cohMapIso_nat, Cx.Hom.comp_H]; rfl

variable {K} (L)

lemma mapS_pullS_mapTrans {K' : C ⥤ D} (τ : K ⟶ K') (x) :
    X.mapS K L R i (pullS L R i (X.mapTrans τ) x) =
      X.natS R i (whiskerRight τ L) (X.mapS K' L R i x) := by
  rw [mapS_apply, pullS_apply, ← AddMonoidHom.comp_apply,
    ← Cx.comp_H, cohMapIso_trans, Cx.comp_H]; rfl

lemma mapS_id (x) :
    X.mapS (𝟭 C) F R i x = pullS F R i X.mapIdIso.inv x := by
  have h : pull (via F R) X.mapIdIso.inv = (X.cohMapIso (𝟭 C) (via F R)).hom :=
    Cx.Hom.ext fun _ y ↦ coh_ext fun j q ↦ val_pull_mapIdIso_inv _ y j q
  rw [pullS_apply, h]; rfl

variable (K)

lemma mapS_comp (M : D ⥤ E) (N : E ⥤ TopCat.{0}) (x) :
    X.mapS (K ⋙ M) N R i (pullS N R i (X.mapCompIso K M).hom x) =
      X.mapS K (M ⋙ N) R i ((X.map K).mapS M N R i x) := by
  have h : pull (via N R) (X.mapCompIso K M).hom ≫ (X.cohMapIso (K ⋙ M) (via N R)).hom =
      ((X.map K).cohMapIso M (via N R)).hom ≫ (X.cohMapIso K (M.op ⋙ via N R)).hom :=
    Cx.Hom.ext fun _ y ↦ coh_ext fun j q ↦ val_pull_mapCompIso_hom _ _ _ y j q
  rw [mapS_apply, pullS_apply, ← AddMonoidHom.comp_apply, ← Cx.comp_H, h, Cx.comp_H]; rfl

end

end OAI.NumberTheory.Transcendence.Cell
