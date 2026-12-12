module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cohom
public import OAI.NumberTheory.Transcendence.Deep.ATower.Base

/-! # Linear API for étale cohomology of cells

First section mirrors `OAI.NumberTheory.Transcendence.Lefschetz.HS` (Betti).
For cohomology with coefficients in (the left module of) a ring:
* `Cell.pullEX`: pullback for cell morphisms.
* `Cell.natEX`: pullback for natural transformations of diagrams.
* `Cell.mapEX`: compatibility with `Cell.map`.
* `Cell.postEX`: change of coefficients (also for arbitrary coefficients).

For `mapEX` interaction with composites, consider:


(unblocks unification at instance transparency).

Second section: ℤp- and ℚp-cohomology. We use classical étale
cohomology: first constant discrete coefficients ℤ/pⁿ, then
ordinary inverse limit of the cohomology groups, then tensor with
ℚp. Thus we are not using a derived inverse limit convention or
pro-étale cohomology.

* `Cell.etTowerX`: tower. `Cell.ETZX`, `Cell.ETX`: integral, rational.
* `Cell.etTower`, `Cell.ETZ`, `Cell.ET` when `C = SFT S`
  (analogous to `HEX` / `Het`).
* `Cell.pullEtTowerX`, `Cell.natEtTowerX`: tower homomorphisms.
  Use `.lim` and `.rat` for integral, rational (abbreviated
  `pullETZX`, `pullETX`, etc.).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Cell

open Et

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {X Y Z : Cell C} {F G H : C ⥤ Scheme.{0}}

section
variable (F) (R : Type*) [Ring R] (i : ℤ)

/-- Pullback in étale cohomology for a cell morphism. -/
def pullEX (f : X ⟶ Y) : Y.HEX F R i →ₗ[R] X.HEX F R i :=
  (pull _ f).HLinear (pull_linear _ _ f) i

lemma pullEX_apply (f : X ⟶ Y) (x : Y.HEX F R i) :
    pullEX F R i f x = (pull (via F R) f).H i x := rfl

@[simp] lemma pullEX_id : pullEX F R i (𝟙 X) = LinearMap.id := by
  ext; simp [pullEX_apply]

@[simp] lemma pullEX_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullEX F R i (f ≫ g) = pullEX F R i f ∘ₗ pullEX F R i g := by
  ext; simp [pullEX_apply]

lemma pullEX_comp_apply (f : X ⟶ Y) (g : Y ⟶ Z) (x : Z.HEX F R i) :
    pullEX F R i (f ≫ g) x = pullEX F R i f (pullEX F R i g x) := by rw [pullEX_comp]; rfl

@[simp] lemma pullEX_zero : pullEX F R i (0 : X ⟶ Y) = 0 := by ext; simp [pullEX_apply]

@[simp] lemma pullEX_add (f g : X ⟶ Y) :
    pullEX F R i (f + g) = pullEX F R i f + pullEX F R i g := by ext; simp [pullEX_apply]

def pullEXAdd : (X ⟶ Y) →+ (Y.HEX F R i →ₗ[R] X.HEX F R i) where
  toFun := pullEX F R i
  map_zero' := pullEX_zero ..
  map_add' := pullEX_add F R i

@[simp] lemma pullEXAdd_apply (f : X ⟶ Y) :
    pullEXAdd F R i f = pullEX F R i f := rfl

@[simp] lemma pullEX_neg (f : X ⟶ Y) : pullEX F R i (-f) = -pullEX F R i f :=
  map_neg (pullEXAdd ..) _

@[simp] lemma pullEX_sub (f g : X ⟶ Y) :
    pullEX F R i (f - g) = pullEX F R i f - pullEX F R i g :=
  map_sub (pullEXAdd ..) _ _

lemma pullEX_sum {ι : Type*} (s : Finset ι) (f : ι → (X ⟶ Y)) :
    pullEX F R i (∑ k ∈ s, f k) = ∑ k ∈ s, pullEX F R i (f k) :=
  map_sum (pullEXAdd ..) _ _

def pullEXIso (e : X ≅ Y) : Y.HEX F R i ≃ₗ[R] X.HEX F R i :=
  .ofLinearMap (pullEX F R i e.hom) (pullEX F R i e.inv)
    (by rw [← pullEX_comp, e.hom_inv_id, pullEX_id])
    (by rw [← pullEX_comp, e.inv_hom_id, pullEX_id])

@[simp] lemma pullEXIso_apply (e : X ≅ Y) (y : Y.HEX F R i) :
    pullEXIso F R i e y = pullEX F R i e.hom y := rfl

@[simp] lemma pullEXIso_symm_apply (e : X ≅ Y) (x : X.HEX F R i) :
    (pullEXIso F R i e).symm x = pullEX F R i e.inv x := rfl

lemma pullEX_bijective_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (pullEX F R i f) :=
  (pullEXIso F R i (asIso f)).bijective

end

section
variable (X) (R : Type*) [Ring R] (i : ℤ)

/-- Pullback for a natural transformation of diagrams of schemes. -/
def natEX (f : F ⟶ G) : X.HEX G R i →ₗ[R] X.HEX F R i :=
  (X.cohNat (viaPull R f)).HLinear (cohNat_linear (viaPull_linear _ f)) i

lemma natEX_apply (f : F ⟶ G) (x : X.HEX G R i) :
    X.natEX R i f x = (X.cohNat (viaPull R f)).H i x := rfl

lemma natEX_congr {f g : F ⟶ G} (h : ∀ k, f.app (X.X k) = g.app (X.X k)) :
    X.natEX R i f = X.natEX R i g := by
  have : X.cohNat (viaPull R f) = X.cohNat (viaPull R g) :=
    X.cohNat_congr fun k ↦ congrArg (fun m => Et.pull R m) (h k)
  ext x
  rw [natEX_apply, natEX_apply, this]

@[simp] lemma natEX_id : X.natEX R i (𝟙 F) = LinearMap.id := by
  ext x; simp only [natEX_apply, viaPull_id, cohNat_id, Cx.Hom.id_H]; rfl

@[simp] lemma natEX_comp (f : F ⟶ G) (g : G ⟶ H) :
    X.natEX R i (f ≫ g) = X.natEX R i f ∘ₗ X.natEX R i g := by
  ext x
  rw [LinearMap.comp_apply, natEX_apply, natEX_apply, natEX_apply,
    viaPull_comp, cohNat_comp, Cx.Hom.comp_H]; rfl

lemma natEX_comp_apply (f : F ⟶ G) (g : G ⟶ H) (x : X.HEX H R i) :
    X.natEX R i (f ≫ g) x = X.natEX R i f (X.natEX R i g x) := by rw [natEX_comp]; rfl

def natEXIso (e : F ≅ G) : X.HEX G R i ≃ₗ[R] X.HEX F R i :=
  .ofLinearMap (X.natEX R i e.hom) (X.natEX R i e.inv)
    (by rw [← natEX_comp, e.hom_inv_id, natEX_id])
    (by rw [← natEX_comp, e.inv_hom_id, natEX_id])

@[simp] lemma natEXIso_apply (e : F ≅ G) (x : X.HEX G R i) :
    X.natEXIso R i e x = X.natEX R i e.hom x := rfl

@[simp] lemma natEXIso_symm_apply (e : F ≅ G) (x : X.HEX F R i) :
    (X.natEXIso R i e).symm x = X.natEX R i e.inv x := rfl

lemma natEX_bijective_of_isIso (f : F ⟶ G) [IsIso f] :
    Function.Bijective (X.natEX R i f) :=
  (X.natEXIso R i (asIso f)).bijective

variable {X}

lemma pullEX_natEX (f : X ⟶ Y) (g : F ⟶ G) (x : Y.HEX G R i) :
    pullEX F R i f (Y.natEX R i g x) = X.natEX R i g (pullEX G R i f x) := by
  rw [natEX_apply, natEX_apply, pullEX_apply, pullEX_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, cohNat_naturality]

end

section
variable (X F) (i : ℤ) {A B B' : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup B']

/-- Change coefficients in étale cohomology. -/
def postEX (a : A →+ B) : X.HEX F A i →+ X.HEX F B i :=
  (X.cohNat (viaPost F a)).H i

lemma postEX_apply (a : A →+ B) (x : X.HEX F A i) :
    X.postEX F i a x = (X.cohNat (viaPost F a)).H i x := rfl

@[simp] lemma postEX_id : X.postEX F i (AddMonoidHom.id A) = AddMonoidHom.id _ := by
  rw [postEX, viaPost_id, cohNat_id, Cx.Hom.id_H]

@[simp] lemma postEX_comp (b : B →+ B') (a : A →+ B) :
    X.postEX F i (b.comp a) = (X.postEX F i b).comp (X.postEX F i a) := by
  rw [postEX, viaPost_comp, cohNat_comp, Cx.Hom.comp_H]; rfl

lemma postEX_comp_apply (b : B →+ B') (a : A →+ B) (x) :
    X.postEX F i (b.comp a) x = X.postEX F i b (X.postEX F i a x) := by rw [postEX_comp]; rfl

@[simp] lemma postEX_zero : X.postEX F i (0 : A →+ B) = 0 := by
  rw [postEX, viaPost_zero, cohNat_zero, Cx.Hom.zero_H]

@[simp] lemma postEX_add (a b : A →+ B) :
    X.postEX F i (a + b) = X.postEX F i a + X.postEX F i b := by
  rw [postEX, viaPost_add, cohNat_add, Cx.Hom.add_H]; rfl

def postEXAdd : (A →+ B) →+ (X.HEX F A i →+ X.HEX F B i) where
  toFun := X.postEX F i
  map_zero' := postEX_zero ..
  map_add' := postEX_add _ _ _

@[simp] lemma postEXAdd_apply (a : A →+ B) :
    X.postEXAdd F i a = X.postEX F i a := rfl

@[simp] lemma postEX_neg (a : A →+ B) : X.postEX F i (-a) = -X.postEX F i a :=
  map_neg (postEXAdd ..) _

@[simp] lemma postEX_sub (a b : A →+ B) :
    X.postEX F i (a - b) = X.postEX F i a - X.postEX F i b :=
  map_sub (postEXAdd ..) _ _

variable {R S : Type*} [Ring R] [Ring S]

lemma postEX_semilinear [Module R A] [Module S B]
    (a : A →+ B) (σ : R →+* S) (h : ∀ (r : R) x, a (r • x) = σ r • a x)
    (r : R) (x : X.HEX F A i) :
    X.postEX F i a (r • x) = σ r • X.postEX F i a x :=
  (cohNat_semilinear (viaPost_semilinear F a σ h)).H_smul r x

lemma postEX_linear [Module R A] [Module R B]
    (a : A →+ B) (h : ∀ (r : R) x, a (r • x) = r • a x)
    (r : R) (x : X.HEX F A i) :
    X.postEX F i a (r • x) = r • X.postEX F i a x :=
  X.postEX_semilinear F i a (.id _) h r x

@[simp] lemma postEX_smulMap [Module R A] (r : R) (x : X.HEX F A i) :
    X.postEX F i (DistribSMul.toAddMonoidHom A r) x = r • x :=
  by
    rw [postEX_apply]
    have : X.cohNat (viaPost F (DistribSMul.toAddMonoidHom A r)) = (X.CEX F A).smulMap r := by
      ext j y k q
      rw [val_cohNat, viaPost_app, post_smul]
      rfl
    rw [this, Cx.smulMap_H_apply]

def postEXLinear [Module R A] [Module S B] {σ : R →+* S}
    (a : A →ₛₗ[σ] B) : X.HEX F A i →ₛₗ[σ] X.HEX F B i where
  __ := X.postEX F i a.toAddMonoidHom
  map_smul' := X.postEX_semilinear F i _ σ (map_smulₛₗ a)

@[simp] lemma postEXLinear_apply [Module R A] [Module S B] {σ : R →+* S}
    (a : A →ₛₗ[σ] B) (x : X.HEX F A i) :
    X.postEXLinear F i a x = X.postEX F i a.toAddMonoidHom x := rfl

end

section
variable (X F) (i : ℤ) {R S : Type*} [Ring R] [Ring S]

/-- Change coefficients along a ring hom. -/
def coeffEX (σ : R →+* S) : X.HEX F R i →ₛₗ[σ] X.HEX F S i where
  __ := X.postEX F i σ.toAddMonoidHom
  map_smul' := X.postEX_semilinear F i _ σ (map_mul σ)

@[simp] lemma coeffEX_apply (σ : R →+* S) (x : X.HEX F R i) :
    X.coeffEX F i σ x = X.postEX F i σ.toAddMonoidHom x := rfl

variable {F}

lemma postEX_natEX (a : R →+ S) (f : F ⟶ G) (x : X.HEX G R i) :
    X.postEX F i a (X.natEX R i f x) = X.natEX S i f (X.postEX G i a x) := by
  rw [postEX_apply, postEX_apply, natEX_apply, natEX_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H,
    ← cohNat_comp, ← cohNat_comp, viaPost_viaPull]

variable {X} (F)

lemma postEX_pullEX (a : R →+ S) (f : X ⟶ Y) (x : Y.HEX F R i) :
    X.postEX F i a (pullEX F R i f x) = pullEX F S i f (Y.postEX F i a x) := by
  rw [postEX_apply, postEX_apply, pullEX_apply, pullEX_apply,
    ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, cohNat_naturality]

end

section


variable (X) (K : C ⥤ D) (L : D ⥤ Scheme.{0}) (R : Type*) [Ring R] (i : ℤ)

def ofEtCxIso {A B : Cx} [A.Scalar R] [B.Scalar R]
    (e : A ≅ B) (he : e.hom.Linear R) : A.H i ≃ₗ[R] B.H i where
  __ := e.hom.HLinear he i
  invFun := e.inv.H i
  left_inv x := by
    change e.inv.H i (e.hom.H i x) = x
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, e.hom_inv_id, Cx.id_H]; rfl
  right_inv x := by
    change e.hom.H i (e.inv.H i x) = x
    rw [← AddMonoidHom.comp_apply, ← Cx.comp_H, e.inv_hom_id, Cx.id_H]; rfl

def mapEX : (X.map K).HEX L R i ≃ₗ[R] X.HEX (K ⋙ L) R i :=
  ofEtCxIso R i (X.cohMapIso K (via L R)) (X.cohMapIso_linear K (via L R) R)

lemma mapEX_apply (x) : X.mapEX K L R i x = (X.cohMapIso K (via L R)).hom.H i x := rfl

lemma mapEX_symm_apply (x) :
    (X.mapEX K L R i).symm x = (X.cohMapIso K (via L R)).inv.H i x := rfl

variable {X}

lemma mapEX_pullEX (f : X ⟶ Y) (x) :
    X.mapEX K L R i (pullEX L R i (mapMap K f) x) =
      pullEX (K ⋙ L) R i f (Y.mapEX K L R i x) := by
  rw [mapEX_apply, pullEX_apply, ← AddMonoidHom.comp_apply,
    ← Cx.comp_H, cohMapIso_naturality, Cx.comp_H]; rfl

variable (X)

lemma mapEX_postEX (S : Type*) [Ring S] (a : R →+ S) (x) :
    X.mapEX K L S i ((X.map K).postEX L i a x) =
      X.postEX (K ⋙ L) i a (X.mapEX K L R i x) := by
  rw [mapEX_apply, postEX_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, cohMapIso_nat, Cx.Hom.comp_H]; rfl

open CategoryTheory.Functor
variable {L}

lemma mapEX_natEX {L' : D ⥤ Scheme.{0}} (f : L ⟶ L') (x) :
    X.mapEX K L R i ((X.map K).natEX R i f x) =
      X.natEX R i (whiskerLeft K f) (X.mapEX K L' R i x) := by
  rw [mapEX_apply, natEX_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, cohMapIso_nat, Cx.Hom.comp_H]; rfl

variable {K} (L)

lemma mapEX_pullEX_mapTrans {K' : C ⥤ D} (τ : K ⟶ K') (x) :
    X.mapEX K L R i (pullEX L R i (X.mapTrans τ) x) =
      X.natEX R i (whiskerRight τ L) (X.mapEX K' L R i x) := by
  rw [mapEX_apply, pullEX_apply, ← AddMonoidHom.comp_apply,
    ← Cx.comp_H, cohMapIso_trans, Cx.comp_H]; rfl

lemma mapEX_id (x) :
    X.mapEX (𝟭 C) F R i x = pullEX F R i X.mapIdIso.inv x := by
  have h : pull (via F R) X.mapIdIso.inv = (X.cohMapIso (𝟭 C) (via F R)).hom :=
    Cx.Hom.ext fun _ y ↦ coh_ext fun j q ↦ val_pull_mapIdIso_inv _ y j q
  rw [pullEX_apply, h]; rfl

variable (K)

lemma mapEX_comp (M : D ⥤ E) (N : E ⥤ Scheme.{0}) (x) :
    X.mapEX (K ⋙ M) N R i (pullEX N R i (X.mapCompIso K M).hom x) =
      X.mapEX K (M ⋙ N) R i ((X.map K).mapEX M N R i x) := by
  have h : pull (via N R) (X.mapCompIso K M).hom ≫ (X.cohMapIso (K ⋙ M) (via N R)).hom =
      ((X.map K).cohMapIso M (via N R)).hom ≫ (X.cohMapIso K (M.op ⋙ via N R)).hom :=
    Cx.Hom.ext fun _ y ↦ coh_ext fun j q ↦ val_pull_mapCompIso_hom _ _ _ y j q
  rw [mapEX_apply, pullEX_apply, ← AddMonoidHom.comp_apply, ← Cx.comp_H, h, Cx.comp_H]; rfl

end

end OAI.NumberTheory.Transcendence.Cell

namespace OAI.NumberTheory.Transcendence

open Deep
variable {C D : Type*} [Category* C] [Category* D]
  {X Y Z : Cell C} {F G H : C ⥤ Scheme.{0}}
  {S : Scheme.{0}} (p : ℕ) [Fact p.Prime] (i : ℤ)

namespace Cell
variable (X F)

/-- Tower for adic étale cohomology. -/
abbrev etTowerX : ATower.{1} p where
  X n := X.HEX F (ZMod (p^n)) i
  kill n x := by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^n)), ZMod.natCast_self, zero_smul]
  map h := X.postEX F i ((ATower.base p).map h)
  map_self {n} x := by
    have e : (ATower.base p).map (le_refl n) = AddMonoidHom.id _ := AddMonoidHom.ext
      (ATower.map_self _)
    rw [e, postEX_id]; rfl
  map_map h g x := by
    have e : ((ATower.base p).map h).comp ((ATower.base p).map g) =
        (ATower.base p).map (h.trans g) := AddMonoidHom.ext (ATower.map_map _ h g)
    rw [← postEX_comp_apply, e]

lemma etTowerX_map {m n} (h : m ≤ n) :
    (X.etTowerX F p i).map h = X.postEX F i ((ATower.base p).map h) := rfl

/-- Integral adic étale cohomology. -/
abbrev ETZX : Type 1 := (X.etTowerX F p i).Lim

/-- Rational adic étale cohomology. -/
abbrev ETX : Type 1 := (X.etTowerX F p i).Rat

section
variable (X : Cell (SFT S)) (p : ℕ) [Fact p.Prime] (i : ℤ)

abbrev etTower := X.etTowerX (SFT.forget S) p i

abbrev ETZ := X.ETZX (SFT.forget S) p i

abbrev ET := X.ETX (SFT.forget S) p i

end

section Pull

variable {X}

/-- Pullback in adic étale cohomology. -/
def pullEtTowerX (f : X ⟶ Y) : (Y.etTowerX F p i).Hom (X.etTowerX F p i) where
  f n := (pullEX F (ZMod (p^n)) i f).toAddMonoidHom
  comm h x := postEX_pullEX F i ((ATower.base p).map h) f x

@[simp] lemma pullEtTowerX_f (f : X ⟶ Y) (n : ℕ) :
    (pullEtTowerX F p i f).f n = (pullEX F (ZMod (p^n)) i f).toAddMonoidHom := rfl

@[simp] abbrev pullETZX (f : X ⟶ Y) : Y.ETZX F p i →ₗ[ℤ_[p]] X.ETZX F p i :=
  (pullEtTowerX F p i f).lim

@[simp] abbrev pullETX (f : X ⟶ Y) : Y.ETX F p i →ₗ[ℚ_[p]] X.ETX F p i :=
  (pullEtTowerX F p i f).rat

@[simp] lemma pullEtTowerX_id : pullEtTowerX F p i (𝟙 X) = ATower.Hom.id _ := by
  ext; simp

@[simp] lemma pullEtTowerX_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullEtTowerX F p i (f ≫ g) =
      (pullEtTowerX F p i f).comp (pullEtTowerX F p i g) := by
  ext; simp

example (f : X ⟶ Y) (g : Y ⟶ Z) :
    pullETX F p i (f ≫ g) = pullETX F p i f ∘ₗ pullETX F p i g := by simp

@[simp] lemma pullEtTowerX_zero : pullEtTowerX F p i (0 : X ⟶ Y) = 0 := by
  ext; simp

@[simp] lemma pullEtTowerX_add (f g : X ⟶ Y) :
    pullEtTowerX F p i (f + g) = pullEtTowerX F p i f + pullEtTowerX F p i g := by
  ext; simp

def pullEtTowerXAdd : (X ⟶ Y) →+ (Y.etTowerX F p i).Hom (X.etTowerX F p i) where
  toFun := pullEtTowerX F p i
  map_zero' := pullEtTowerX_zero F p i
  map_add' := pullEtTowerX_add F p i

@[simp] lemma pullEtTowerX_neg (f : X ⟶ Y) :
    pullEtTowerX F p i (-f) = -pullEtTowerX F p i f :=
  map_neg (pullEtTowerXAdd F p i) f

@[simp] lemma pullEtTowerX_sub (f g : X ⟶ Y) :
    pullEtTowerX F p i (f - g) = pullEtTowerX F p i f - pullEtTowerX F p i g :=
  map_sub (pullEtTowerXAdd F p i) f g

lemma pullEtTowerX_bijective_of_isIso (f : X ⟶ Y) [IsIso f] (n : ℕ) :
    Function.Bijective ((pullEtTowerX F p i f).f n) :=
  pullEX_bijective_of_isIso F (ZMod (p^n)) i f

lemma pullETZX_bijective_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (pullETZX F p i f) :=
  (pullEtTowerX F p i f).lim_bijective (pullEtTowerX_bijective_of_isIso F p i f)

lemma pullETX_bijective_of_isIso (f : X ⟶ Y) [IsIso f] :
    Function.Bijective (pullETX F p i f) :=
  (pullEtTowerX F p i f).rat_bijective (pullEtTowerX_bijective_of_isIso F p i f)

end Pull

section Nat
variable {F}

/-- Pullback for diagrams in adic étale cohomology. -/
def natEtTowerX (f : F ⟶ G) : (X.etTowerX G p i).Hom (X.etTowerX F p i) where
  f n := (X.natEX (ZMod (p^n)) i f).toAddMonoidHom
  comm h x := X.postEX_natEX i ((ATower.base p).map h) f x

@[simp] lemma natEtTowerX_f (f : F ⟶ G) (n : ℕ) :
    (X.natEtTowerX p i f).f n = (X.natEX (ZMod (p^n)) i f).toAddMonoidHom := rfl

@[simp] lemma natEtTowerX_id : X.natEtTowerX p i (𝟙 F) = ATower.Hom.id _ := by
  ext; simp

@[simp] lemma natEtTowerX_comp (f : F ⟶ G) (g : G ⟶ H) :
    X.natEtTowerX p i (f ≫ g) =
      (X.natEtTowerX p i f).comp (X.natEtTowerX p i g) := by
  ext; simp

lemma natEtTowerX_congr {f g : F ⟶ G} (h : ∀ k, f.app (X.X k) = g.app (X.X k)) :
    X.natEtTowerX p i f = X.natEtTowerX p i g := by
  ext; simp [natEX_congr _ _ _ h]

lemma natEtTowerX_bijective_of_isIso (f : F ⟶ G) [IsIso f] (n : ℕ) :
    Function.Bijective ((X.natEtTowerX p i f).f n) :=
  X.natEX_bijective_of_isIso (ZMod (p^n)) i f

@[simp] abbrev natETZX (f : F ⟶ G) : X.ETZX G p i →ₗ[ℤ_[p]] X.ETZX F p i :=
  (X.natEtTowerX p i f).lim

@[simp] abbrev natETX (f : F ⟶ G) : X.ETX G p i →ₗ[ℚ_[p]] X.ETX F p i :=
  (X.natEtTowerX p i f).rat

variable {X}

lemma pullEtTowerX_natEtTowerX (f : X ⟶ Y) (g : F ⟶ G) :
    (pullEtTowerX F p i f).comp (Y.natEtTowerX p i g) =
      (X.natEtTowerX p i g).comp (pullEtTowerX G p i f) :=
  ATower.Hom.ext fun n x => pullEX_natEX (ZMod (p^n)) i f g x

end Nat

section Map


variable (K : C ⥤ D) (L : D ⥤ Scheme.{0}) (p : ℕ) [Fact p.Prime] (i : ℤ)

/-- Comparison under reindexing. -/
def mapEtTowerX :
    ((X.map K).etTowerX L p i).Hom (X.etTowerX (K ⋙ L) p i) where
  f n := (X.mapEX K L (ZMod (p^n)) i).toLinearMap.toAddMonoidHom
  comm h x := (X.mapEX_postEX K L _ i _ ((ATower.base p).map h) x).symm

@[simp] lemma mapEtTowerX_f (n : ℕ) :
    (X.mapEtTowerX K L p i).f n =
      (X.mapEX K L (ZMod (p^n)) i).toLinearMap.toAddMonoidHom := rfl

lemma mapEtTowerX_bijective (n : ℕ) : Function.Bijective ((X.mapEtTowerX K L p i).f n) :=
  (X.mapEX K L (ZMod (p^n)) i).bijective

def mapETZX : (X.map K).ETZX L p i ≃ₗ[ℤ_[p]] X.ETZX (K ⋙ L) p i :=
  (X.mapEtTowerX K L p i).limEquiv (X.mapEtTowerX_bijective K L p i)

def mapETX : (X.map K).ETX L p i ≃ₗ[ℚ_[p]] X.ETX (K ⋙ L) p i :=
  (X.mapEtTowerX K L p i).ratEquiv (X.mapEtTowerX_bijective K L p i)

@[simp] lemma mapETZX_apply (x) :
    X.mapETZX K L p i x = (X.mapEtTowerX K L p i).lim x := rfl

@[simp] lemma mapETX_apply (x) :
    X.mapETX K L p i x = (X.mapEtTowerX K L p i).rat x := rfl

variable {X} in
lemma mapEtTowerX_pullEtTowerX (f : X ⟶ Y) :
    (X.mapEtTowerX K L p i).comp (pullEtTowerX L p i (mapMap K f)) =
      (pullEtTowerX (K ⋙ L) p i f).comp (Y.mapEtTowerX K L p i) :=
  ATower.Hom.ext fun n x => mapEX_pullEX K L (ZMod (p^n)) i f x

open CategoryTheory.Functor

variable {L} in
lemma mapEtTowerX_natEtTowerX {L' : D ⥤ Scheme.{0}} (f : L ⟶ L') :
    (X.mapEtTowerX K L p i).comp ((X.map K).natEtTowerX p i f) =
      (X.natEtTowerX p i (whiskerLeft K f)).comp (X.mapEtTowerX K L' p i) :=
  ATower.Hom.ext fun n x => X.mapEX_natEX K (ZMod (p^n)) i f x

variable {K} in
lemma mapEtTowerX_pullEtTowerX_mapTrans {K' : C ⥤ D} (τ : K ⟶ K') :
    (X.mapEtTowerX K L p i).comp (pullEtTowerX L p i (X.mapTrans τ)) =
      (X.natEtTowerX p i (whiskerRight τ L)).comp (X.mapEtTowerX K' L p i) :=
  ATower.Hom.ext fun n x => X.mapEX_pullEX_mapTrans L (ZMod (p^n)) i τ x

lemma mapEtTowerX_id :
    X.mapEtTowerX (𝟭 C) F p i = pullEtTowerX F p i X.mapIdIso.inv :=
  ATower.Hom.ext fun n x => X.mapEX_id (F := F) (ZMod (p^n)) i x

lemma mapEtTowerX_comp {E : Type*} [Category* E]
    (M : D ⥤ E) (N : E ⥤ Scheme.{0}) :
    (X.mapEtTowerX (K ⋙ M) N p i).comp (pullEtTowerX N p i (X.mapCompIso K M).hom) =
      (X.mapEtTowerX K (M ⋙ N) p i).comp ((X.map K).mapEtTowerX M N p i) :=
  ATower.Hom.ext fun n x => X.mapEX_comp K (ZMod (p^n)) i M N x

end Map
end Cell

/-! ## Single schemes -/

namespace Et

variable {U V W : Scheme.{0}}

def pullH (R : Type*) [Ring R] (f : V ⟶ U) (i : ℤ) :
    cohom R U i →ₗ[R] cohom R V i :=
  (pull R f).HLinear (pull_linear R R f) i

section
variable (R : Type*) [Ring R]

lemma pullH_apply (f : V ⟶ U) (x : cohom R U i) :
    pullH R f i x = (pull R f).H i x := rfl

@[simp] lemma pullH_id : pullH R (𝟙 U) i = LinearMap.id := by
  ext; simp [pullH_apply]

@[simp] lemma pullH_comp (f : U ⟶ V) (g : V ⟶ W) :
    pullH R (f ≫ g) i = pullH R f i ∘ₗ pullH R g i := by
  ext; simp [pullH_apply]

@[simp] lemma pullH_constClass (f : V ⟶ U) (a : R) :
    pullH R f 0 (constClass U a) = constClass V a :=
  pull_constClass f a

lemma post_pullH {T : Type*} [Ring T] (f : V ⟶ U) (g : R →+ T)
    (x : cohom R U i) :
    (post V g).H i (pullH R f i x) = pullH T f i ((post U g).H i x) := by
  rw [pullH_apply, pullH_apply, ← AddMonoidHom.comp_apply, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← Cx.Hom.comp_H, post_pull]

end

variable (U : Scheme.{0}) (p : ℕ) [Fact p.Prime] (i : ℤ)

/-- Tower of étale cohomology. -/
abbrev tower : ATower.{1} p where
  X n := cohom (ZMod (p^n)) U i
  kill n x := by rw [← Nat.cast_smul_eq_nsmul (ZMod (p^n)), ZMod.natCast_self, zero_smul]
  map h := (post U ((ATower.base p).map h)).H i
  map_self {n} x := by
    have e : (ATower.base p).map (le_refl n) = AddMonoidHom.id _ := AddMonoidHom.ext
      (ATower.map_self _)
    rw [e, post_id, Cx.Hom.id_H]; rfl
  map_map h g x := by
    have e : ((ATower.base p).map h).comp ((ATower.base p).map g) =
        (ATower.base p).map (h.trans g) := AddMonoidHom.ext (ATower.map_map _ h g)
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, ← post_comp, e]

lemma tower_map {m n} (h : m ≤ n) :
    (tower U p i).map h = (post U ((ATower.base p).map h)).H i := rfl

abbrev cohomZ := (tower U p i).Lim

abbrev cohomQ := (tower U p i).Rat

variable {U}

def pullTower (f : U ⟶ V) : (tower V p i).Hom (tower U p i) where
  f n := (pullH (ZMod (p^n)) f i).toAddMonoidHom
  comm h x := post_pullH i _ f ((ATower.base p).map h) x

@[simp] lemma pullTower_f (f : U ⟶ V) (n : ℕ) :
    (pullTower p i f).f n = (pullH (ZMod (p^n)) f i).toAddMonoidHom := rfl

@[simp] lemma pullTower_id : pullTower p i (𝟙 U) = ATower.Hom.id _ := by ext; simp

@[simp] lemma pullTower_comp (f : U ⟶ V) (g : V ⟶ W) :
    pullTower p i (f ≫ g) = (pullTower p i f).comp (pullTower p i g) := by ext; simp

variable (U)

def constTower : (ATower.base p).Hom (tower U p 0) where
  f _ := constClass U
  comm h x := post_constClass ((ATower.base p).map h) x

@[simp] lemma constTower_f (n : ℕ) :
    (constTower U p).f n = constClass U := rfl

variable {U}

@[simp] lemma pullTower_constTower (f : U ⟶ V) :
    (pullTower p 0 f).comp (constTower V p) = constTower U p := by ext; simp

@[simp] abbrev pullZ (f : U ⟶ V) : cohomZ V p i →ₗ[ℤ_[p]] cohomZ U p i :=
  (pullTower p i f).lim

@[simp] abbrev pullQ (f : U ⟶ V) : cohomQ V p i →ₗ[ℚ_[p]] cohomQ U p i :=
  (pullTower p i f).rat

end Et

end OAI.NumberTheory.Transcendence
