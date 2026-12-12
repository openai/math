module

public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.Geo.Topos.Godement
public import OAI.NumberTheory.Transcendence.Geo.Point.SFT
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.CohNat

/-!
# Étale cohomology

Small étale topology; constant coefficients.

* `Et.cochain A X`, `Et.cohom A X i`: Godement model.
* `Et.pull A f`, `Et.post X g`: cochain maps (use `.H i`, etc).
* `Et.via F A` cochain diagram given a diagram `F : J ⥤ Scheme`.
  `viaPost`, `viaPull`. `cochains A` when `F` is identity.
* `Cell.CEX`, `Cell.HEX` abbreviations for étale cochain
  complex and cohomology of a cell. When `J = SFT S`, `Cell.Cet`,
  `Cell.Het`.
* Coefficient universe arbitrary. Cohomology lives in
  `Type (max 1 u)` (using all geometric points with fields in
  `Type 0`).
* `Et.coeff A X` abbreviation for the sheaf complex. Pullback
  defined by `CxSh.Arrow.rg`, postcomposition by `CxSh.Hom.rg`.
  With RG, mismatched goals under `exact` may cause a timeout (check
  orientations and parameters first!). For high-level proofs in that
  case one can try:
  `attribute [local irreducible] CxSh.Arrow.rg CxSh.Hom.rg`.
  Also, `exact lemmaName ..` (all args implicit) may cost more than
  explicit arguments when RG is involved.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence
open CategoryTheory AlgebraicGeometry

universe u v w
variable {X Y Z : Scheme.{0}}
  {A : Type u} {B : Type v} {D : Type w} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  {R S : Type*} [Ring R] [Ring S]
  {J : Type*} [Category* J]

namespace Et

variable (A)

/-- Constant coefficients. -/
abbrev coeff (X : Scheme.{0}) : CxSh (EtSite X) :=
  CxSh.const _ (Cx.single 0 A)

lemma coeff_isGE (X : Scheme.{0}) : (coeff A X).IsGE 0 :=
  fun _ => Cx.single.isGE

/-- Small étale cochains. -/
abbrev cochain (X : Scheme.{0}) : Cx.{max 1 u} :=
  (coeff A X).Rsections

/-- Small étale cohomology. -/
abbrev cohom (X : Scheme.{0}) (i : ℤ) : AddCommGrpCat.{max 1 u} :=
  (cochain A X).H i

/-- Pullback. -/
@[implicit_reducible] def pull (f : X ⟶ Y) :
    cochain A Y ⟶ₖ cochain A X :=
  (CxSh.Arrow.const (EtSite.map f) (.id _)).rg

@[simp] lemma pull_id : pull A (𝟙 X) = Cx.Hom.id _ := by
  rw [pull, EtSite.map_id]
  exact CxSh.Arrow.rg_id

@[simp] lemma pull_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    pull A (f ≫ g) = (pull A f).comp (pull A g) := by
  rw [pull, EtSite.map_comp, pull, pull]
  rw [← CxSh.Arrow.rg_comp]
  rfl

variable (R) in
lemma pull_linear [Module R A] (f : X ⟶ Y) : (pull A f).Linear R := by
  unfold pull
  apply CxSh.Arrow.Linear.rg
  exact fun _ _ _ _ => rfl

variable {A}

abbrev coeffPost (X : Scheme.{0}) (g : A →+ B) : (coeff A X).Hom (coeff B X) where
  app _ := Cx.single.map 0 g
  map _ := Sheets.map_const _ ((Cx.single.map 0 g).f _)

/-- Change of coefficients. -/
@[implicit_reducible] def post (X : Scheme.{0}) (g : A →+ B) :
    cochain A X ⟶ₖ cochain B X :=
  (coeffPost X g).rg

@[simp] lemma post_id : post X (AddMonoidHom.id A) = Cx.Hom.id _ :=
  CxSh.Hom.rg_id (A := coeff A X)

@[simp] lemma post_comp (g : B →+ D) (h : A →+ B) :
    post X (g.comp h) = (post X g).comp (post X h) :=
  CxSh.Hom.rg_comp (coeffPost X g) (coeffPost X h)

@[simp] lemma post_zero : post X (0 : A →+ B) = 0 :=
  CxSh.Hom.rg_zero (A := coeff A X) (B := coeff B X)

@[simp] lemma post_add (g h : A →+ B) :
    post X (g+h) = post X g + post X h :=
  CxSh.Hom.rg_add (coeffPost X g) (coeffPost X h)

lemma post_semilinear [Module R A] [Module S B]
    (g : A →+ B) (σ : R →+* S) (hg : ∀ (r : R) x, g (r • x) = σ r • g x) :
    (post X g).Semilinear σ := by
  unfold post
  apply CxSh.Hom.Semilinear.rg
  exact fun _ => Cx.single.semilinear_map hg

variable (R) in
lemma post_linear [Module R A] [Module R B]
    (g : A →+ B) (hg : ∀ (r : R) x, g (r • x) = r • g x) :
    (post X g).Linear R :=
  post_semilinear g (RingHom.id R) hg

lemma post_smul [Module R A] (r : R) :
    post X (DistribSMul.toAddMonoidHom A r) = (cochain A X).smulMap r :=
  (coeff A X).rg_smulMap r

lemma rg_post_pull (g : A →+ B) (f : X ⟶ Y) :
    (post X g).comp (pull A f) =
      (CxSh.Arrow.const (EtSite.map f) (Cx.single.map 0 g)).rg := by
  rw [post, pull, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp]
  change (CxSh.Arrow.const ((EtSite.map f).comp (.id _)) (Cx.single.map 0 g)).rg = _
  rw [Geom.comp_id]

lemma rg_pull_post (f : X ⟶ Y) (g : A →+ B) :
    (pull B f).comp (post Y g) =
      (CxSh.Arrow.const (EtSite.map f) (Cx.single.map 0 g)).rg := by
  rw [post, pull, ← CxSh.Hom.rg_arrow, ← CxSh.Arrow.rg_comp]
  change (CxSh.Arrow.const ((Geom.id _).comp (EtSite.map f)) (Cx.single.map 0 g)).rg = _
  rw [Geom.id_comp]

lemma post_pull (g : A →+ B) (f : X ⟶ Y) :
    (post X g).comp (pull A f) = (pull B f).comp (post Y g) :=
  (rg_post_pull g f).trans (rg_pull_post f g).symm

/-! ## Diagrams -/

/-- Étale cochains in a diagram. -/
abbrev via (F : J ⥤ Scheme.{0}) (A : Type u) [AddCommGroup A] :
    Jᵒᵖ ⥤ Cx.{max 1 u} where
  obj j := cochain A (F.obj j.unop)
  map f := pull A (F.map f.unop)
  map_id _ := by rw [unop_id, F.map_id, pull_id]; rfl
  map_comp _ _ := by rw [unop_comp, F.map_comp, pull_comp]; rfl

abbrev cochains (A : Type u) [AddCommGroup A] : Scheme.{0}ᵒᵖ ⥤ Cx.{max 1 u} where
  obj X := cochain A X.unop
  map f := pull A f.unop
  map_id _ := pull_id ..
  map_comp _ _ := pull_comp ..

variable (F : J ⥤ Scheme.{0}) {G H : J ⥤ Scheme.{0}}

instance [Module R A] : Cx.ScalarF R (via F A) where
  scalar j := (inferInstance : (cochain A (F.obj j.unop)).Scalar R)
  linear _ := pull_linear A R _

instance [Module R A] : Cx.ScalarF R (cochains A) where
  scalar X := (inferInstance : (cochain A X.unop).Scalar R)
  linear _ := pull_linear A R _

lemma via_eq : via F A = F.op ⋙ cochains A := rfl

lemma via_obj (j : Jᵒᵖ) : (via F A).obj j = cochain A (F.obj j.unop) := rfl

lemma via_map {i j : Jᵒᵖ} (f : i ⟶ j) : (via F A).map f = pull A (F.map f.unop) := rfl

lemma cochains_obj (X : Scheme.{0}ᵒᵖ) : (cochains A).obj X = cochain A X.unop := rfl

lemma cochains_map {X Y : Scheme.{0}ᵒᵖ} (f : X ⟶ Y) :
    (cochains A).map f = pull A f.unop := rfl

/-- Change of coefficients in a diagram. -/
def viaPost (g : A →+ B) : Cx.NatX (via F A) (via F B) where
  app j := post (F.obj j.unop) g
  naturality f := (post_pull g (F.map f.unop)).symm

@[simp] lemma viaPost_app (g : A →+ B) (j : Jᵒᵖ) :
    (viaPost F g).app j = post (F.obj j.unop) g := rfl

@[simp] lemma viaPost_id : viaPost F (AddMonoidHom.id A) = Cx.NatX.id _ :=
  Cx.NatX.ext fun _ => post_id

@[simp] lemma viaPost_comp (g : B →+ D) (h : A →+ B) :
    viaPost F (g.comp h) = (viaPost F g).comp (viaPost F h) :=
  Cx.NatX.ext fun _ => post_comp g h

@[simp] lemma viaPost_zero : viaPost F (0 : A →+ B) = 0 :=
  Cx.NatX.ext fun _ => post_zero

@[simp] lemma viaPost_add (g h : A →+ B) :
    viaPost F (g+h) = viaPost F g + viaPost F h :=
  Cx.NatX.ext fun _ => post_add g h

lemma viaPost_semilinear [Module R A] [Module S B]
    (g : A →+ B) (σ : R →+* S) (hg : ∀ (r : R) x, g (r • x) = σ r • g x) :
    (viaPost F g).Semilinear σ :=
  fun _ => post_semilinear g σ hg

variable (R) in
lemma viaPost_linear [Module R A] [Module R B]
    (g : A →+ B) (hg : ∀ (r : R) x, g (r • x) = r • g x) :
    (viaPost F g).Linear R :=
  fun _ => post_linear R g hg

/-- Change of coefficients. -/
def postNat (g : A →+ B) : Cx.NatX (cochains A) (cochains B) where
  app X := post X.unop g
  naturality f := (post_pull g f.unop).symm

@[simp] lemma postNat_app (g : A →+ B) (X : Scheme.{0}ᵒᵖ) :
    (postNat g).app X = post X.unop g := rfl

variable {F}

/-- Pullback on diagrams. -/
def viaPull (A : Type u) [AddCommGroup A] (f : F ⟶ G) :
    Cx.NatX (via G A) (via F A) where
  app j := pull A (f.app j.unop)
  naturality h := by
    rw [via_map, via_map, ← pull_comp, ← pull_comp, f.naturality]

@[simp] lemma viaPull_app (f : F ⟶ G) (j : Jᵒᵖ) :
    (viaPull A f).app j = pull A (f.app j.unop) := rfl

@[simp] lemma viaPull_id : viaPull A (𝟙 F) = Cx.NatX.id _ :=
  Cx.NatX.ext fun _ => pull_id A

@[simp] lemma viaPull_comp (f : F ⟶ G) (g : G ⟶ H) :
    viaPull A (f ≫ g) = (viaPull A f).comp (viaPull A g) :=
  Cx.NatX.ext fun j => pull_comp A (f.app j.unop) (g.app j.unop)

lemma viaPost_viaPull (g : A →+ B) (f : F ⟶ G) :
    (viaPost F g).comp (viaPull A f) = (viaPull B f).comp (viaPost G g) :=
  Cx.NatX.ext fun j => post_pull g (f.app j.unop)

variable (R) in
lemma viaPull_linear [Module R A] (f : F ⟶ G) :
    (viaPull A f).Linear R :=
  fun j => pull_linear A R (f.app j.unop)

/-! ## Constant classes -/

section
variable (A X)

def coeffConst : Cx.single 0 A ⟶ₖ (coeff A X).globalCx where
  f _ := {
    toFun x := CxSh.mkSection _ (fun _ _ => x) (Sheets.map_const _ (fun _ => x))
    map_zero' := rfl
    map_add' _ _ := rfl }
  comm _ _ := rfl

lemma eval_coeffConst (p : X.GeomPt) :
    ((coeff A X).sectionEval (Sh.const _ Unit) p ()).comp (coeffConst X A) =
      Cx.Hom.id _ := rfl

def augMap : Cx.single 0 A ⟶ₖ cochain A X :=
  (coeff A X).intoRsections.comp (coeffConst X A)

variable (R) in
lemma augMap_linear [Module R A] : (augMap X A).Linear R :=
  Cx.Hom.Linear.comp (coeff A X).intoRsections_linear (fun _ _ _ => rfl)

variable {A X}

lemma pull_augMap (f : X ⟶ Y) :
    (pull A f).comp (augMap Y A) = augMap X A := by
  rw [pull, augMap, augMap, ← Cx.Hom.comp_assoc, ← CxSh.Arrow.intoRsections,
    Cx.Hom.comp_assoc]
  rfl

lemma post_augMap (g : A →+ B) :
    (post X g).comp (augMap X A) = (augMap X B).comp (Cx.single.map 0 g) := by
  rw [post, augMap, augMap, ← Cx.Hom.comp_assoc, ← CxSh.Hom.intoRsections,
    Cx.Hom.comp_assoc, Cx.Hom.comp_assoc]
  rfl

/-- Constant cocycle. -/
def aug (X : Scheme.{0}) : A →+ (cochain A X).E 0 :=
  ((augMap X A).f 0).comp (Cx.single.mk 0)

lemma aug_def (a : A) : aug X a = (augMap X A).f 0 (Cx.single.mk 0 a) := rfl

@[simp] lemma cycle_aug (a : A) : (cochain A X).Cycle (aug X a) := by
  rw [aug_def]
  exact (Cx.single.cycle _).map _

@[simp] lemma pull_aug (f : X ⟶ Y) (a : A) :
    (pull A f).f 0 (aug Y a) = aug X a :=
  congrArg (fun k => k.f 0 (Cx.single.mk 0 a)) (pull_augMap f)

@[simp] lemma post_aug (g : A →+ B) (a : A) :
    (post X g).f 0 (aug X a) = aug X (g a) :=
  congrArg (fun k => k.f 0 (Cx.single.mk 0 a)) (post_augMap (X := X) g)

@[simp] lemma aug_smul [Module R A] (r : R) (a : A) :
    aug X (r • a) = r • aug X a :=
  augMap_linear X A R 0 r (Cx.single.mk 0 a)

/-- Constant cohomology class. -/
def constClass (X : Scheme.{0}) : A →+ cohom A X 0 :=
  ((augMap X A).H 0).comp (Cx.single.HEquiv 0 A).symm.toAddMonoidHom

lemma constClass_def (a : A) :
    constClass X a = (augMap X A).H 0 ((Cx.single.HEquiv 0 A).symm a) := rfl

@[simp] lemma cl_aug (a : A) :
    (cochain A X).cl (aug X a) = constClass X a := by
  simp [constClass_def, aug_def, Cx.single.HEquiv_symm_apply]

@[simp] lemma pull_constClass (f : X ⟶ Y) (a : A) :
    (pull A f).H 0 (constClass Y a) = constClass X a := by
  rw [← cl_aug, Cx.Hom.H_cl _ (cycle_aug a)]
  simp

@[simp] lemma post_constClass (g : A →+ B) (a : A) :
    (post X g).H 0 (constClass X a) = constClass X (g a) := by
  rw [← cl_aug, Cx.Hom.H_cl _ (cycle_aug a)]
  simp

@[simp] lemma constClass_smul [Module R A] (r : R) (a : A) :
    constClass X (r • a) = r • constClass X a := by
  rw [← cl_aug, aug_smul, Cx.cl_smul _ (cycle_aug a), cl_aug]
end

end Et

namespace Cell

/-- Étale cochains of a cell on a diagram of schemes. -/
abbrev CEX (c : Cell J) (F : J ⥤ Scheme.{0}) (A : Type u) [AddCommGroup A] :
    Cx.{max 1 u} :=
  c.coh (Et.via F A)

/-- Étale cohomology of a cell on a diagram of schemes. -/
abbrev HEX (c : Cell J) (F : J ⥤ Scheme.{0}) (A : Type u) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{max 1 u} :=
  (c.CEX F A).H i

variable {W : Scheme.{0}}

/-- Étale cochains of a cell of separated finite type schemes over a base. -/
abbrev Cet (c : Cell (SFT W)) (A : Type u) [AddCommGroup A] : Cx.{max 1 u} :=
  c.CEX (SFT.forget W) A

/-- Étale cohomology of a cell of separated finite type schemes over a base. -/
abbrev Het (c : Cell (SFT W)) (A : Type u) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{max 1 u} :=
  c.HEX (SFT.forget W) A i

end Cell
end OAI.NumberTheory.Transcendence
