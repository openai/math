module
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.RingsPresented
public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactBasic
public import Mathlib.RingTheory.Flat.Basic

/-!
# Presented modules: exact structure

Presented modules have an exact category structure with a single probe (the underlying
abelian group). Scalar extension along flat maps is exact.

Also, some convenience API for choosing presentations, building maps between presented
modules from linear maps, transferring short exactness, scalar multiplication,
and finite restriction of scalars (including the case of a quotient ring).
-/

noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

@[expose] public section

/-- Short exactness, stated just in terms of functions. -/
@[mk_iff]
structure ShortExact {M N P : Type*} [Zero P] (f : M → N) (g : N → P) : Prop where
  inj : Function.Injective f
  surj : Function.Surjective g
  exact : Function.Exact f g

section Transport

variable {M N P M' N' P' : Type*} [Zero P] [Zero P'] {f : M → N} {g : N → P}
  {f' : M' → N'} {g' : N' → P'} {E F G : Type*}

theorem shortExact_iff_of_equiv
    [EquivLike E M M'] [EquivLike F N N'] [EquivLike G P P'] [ZeroHomClass G P P']
    (e₁ : E) (e₂ : F) (e₃ : G)
    (left : ∀ x, e₂ (f x) = f' (e₁ x)) (right : ∀ y, e₃ (g y) = g' (e₂ y)) :
    ShortExact f g ↔ ShortExact f' g' := by
  rw [shortExact_iff, shortExact_iff]
  refine and_congr ?_ (and_congr ?_ ?_)
  · unfold Function.Injective
    simp only [(EquivLike.surjective e₁).forall, ← left,
      (EquivLike.injective e₂).eq_iff, (EquivLike.injective e₁).eq_iff]
  · unfold Function.Surjective
    simp only [(EquivLike.surjective e₃).forall, (EquivLike.surjective e₂).exists,
      ← right, (EquivLike.injective e₃).eq_iff]
  · unfold Function.Exact
    simp only [(EquivLike.surjective e₂).forall, ← right,
      ← map_zero e₃, (EquivLike.injective e₃).eq_iff,
      Set.mem_range, (EquivLike.surjective e₁).exists, ← left,
      (EquivLike.injective e₂).eq_iff]

theorem ShortExact.of_equiv (h : ShortExact f' g')
    [EquivLike E M M'] [EquivLike F N N'] [EquivLike G P P'] [ZeroHomClass G P P']
    (e₁ : E) (e₂ : F) (e₃ : G)
    (left : ∀ x, e₂ (f x) = f' (e₁ x)) (right : ∀ y, e₃ (g y) = g' (e₂ y)) :
    ShortExact f g :=
  (shortExact_iff_of_equiv e₁ e₂ e₃ left right).mpr h

end Transport

variable {R S : Type} [CommRing R] [CommRing S]
variable {X Y Z : Presented R}

section Module

variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P] {f : M →ₗ[R] N} {g : N →ₗ[R] P}

variable (S) in
theorem ShortExact.baseChange [Algebra R S] [Module.Flat R S] (h : ShortExact f g) :
    ShortExact (f.baseChange S) (g.baseChange S) :=
  ⟨Module.Flat.lTensor_preserves_injective_linearMap _ h.inj,
    LinearMap.lTensor_surjective S h.surj, Module.Flat.lTensor_exact S h.exact⟩

theorem ShortExact.subtype (hg : Function.Surjective g) :
    ShortExact (LinearMap.ker g).subtype g :=
  ⟨(LinearMap.ker g).subtype_injective, hg, LinearMap.exact_subtype_ker_map g⟩

theorem ShortExact.mkQ (hf : Function.Injective f) :
    ShortExact f (LinearMap.range f).mkQ :=
  ⟨hf, Submodule.mkQ_surjective _, (LinearMap.exact_iff ..).mpr (Submodule.ker_mkQ _)⟩

theorem ShortExact.ker_eq_range (h : ShortExact f g) :
    LinearMap.ker g = LinearMap.range f :=
  (LinearMap.exact_iff ..).mp h.exact

def ShortExact.kerEquiv (h : ShortExact f g) : M ≃ₗ[R] LinearMap.ker g :=
  (LinearEquiv.ofInjective f h.inj).trans (LinearEquiv.ofEq _ _ h.ker_eq_range.symm)

@[simp] theorem ShortExact.kerEquiv_apply (h : ShortExact f g) (m : M) :
    (h.kerEquiv m : N) = f m := rfl

theorem ShortExact.finitePresentation (h : ShortExact f g)
    [Module.FinitePresentation R M] [Module.FinitePresentation R P] :
    Module.FinitePresentation R N := by
  have := Module.FinitePresentation.of_equiv h.kerEquiv
  exact Module.finitePresentation_of_ker _ h.surj

theorem fp_ker_comp
    (hf : Function.Surjective f)
    (hf' : Module.FinitePresentation R (LinearMap.ker f))
    (hg' : Module.FinitePresentation R (LinearMap.ker g)) :
    Module.FinitePresentation R (LinearMap.ker (g.comp f)) := by
  let i : LinearMap.ker f →ₗ[R] LinearMap.ker (g.comp f) :=
    Submodule.inclusion (LinearMap.ker_le_ker_comp _ _)
  let p : LinearMap.ker (g.comp f) →ₗ[R] LinearMap.ker g :=
    f.restrict (by intro; exact id)
  refine ShortExact.finitePresentation (f := i) (g := p)
    ⟨Submodule.inclusion_injective _, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := hf y
    exact ⟨⟨x, hy⟩, rfl⟩
  · intro x
    rw [← Subtype.coe_inj]
    change f x = 0 ↔ _
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨x, rfl⟩; exact x.property⟩

end Module

namespace Presented

instance : Probes (Presented R) where
  Index := Unit
  probe _ := realize R ⋙ forget₂ _ _
  additive _ := inferInstance
  faithful h := hom_ext (LinearMap.ext (h ()))
  lift f g mono range := by
    let g' := g.lin.codRestrict (LinearMap.range f.lin) (range ())
    let e := LinearEquiv.ofInjective f.lin (mono ())
    refine ⟨ofLinear (e.symm.toLinearMap.comp g'), hom_ext (LinearMap.ext (fun x => ?_))⟩
    exact congrArg Subtype.val (e.apply_symm_apply (g' x))
  descend f g epi ker := by
    let g' := (LinearMap.ker f.lin).liftQ g.lin (ker ())
    let e := f.lin.quotKerEquivOfSurjective (epi ())
    refine ⟨ofLinear (g'.comp e.symm.toLinearMap), hom_ext (LinearMap.ext (fun x => ?_))⟩
    exact congrArg g' (e.symm_apply_apply (Submodule.Quotient.mk x))

theorem ses_iff (f : X ⟶ Y) (g : Y ⟶ Z) : SES f g ↔ ShortExact f.lin g.lin :=
  ⟨fun s => ⟨s.inj (), s.surj (), s.exact ()⟩,
    fun h => ⟨fun _ => h.inj, fun _ => h.surj, fun _ => h.exact⟩⟩

theorem pmono_iff (f : X ⟶ Y) : Pmono f ↔ Function.Injective f.lin :=
  ⟨fun h => h (), fun h _ => h⟩

theorem pepi_iff (f : X ⟶ Y) : Pepi f ↔ Function.Surjective f.lin :=
  ⟨fun h => h (), fun h _ => h⟩

theorem isZero_iff : IsZero X ↔ Subsingleton X :=
  ⟨fun h => (subsingleton_of_forall_eq 0 (probe_zero (i := ()) h)),
    fun _ => probe_isZero (fun _ x => Subsingleton.elim (α := X) x 0)⟩

theorem free_isZero : IsZero (free R 0) :=
  isZero_iff.mpr inferInstance

instance : HasZeroObject (Presented R) := ⟨_, free_isZero⟩

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem isExactFn_baseChange [Algebra R S] [Module.Flat R S] :
    IsExactFn (baseChange (algebraMap R S)) where
  add := inferInstance
  map h := (ses_iff ..).mpr (((ses_iff ..).mp h).baseChange S |>.of_equiv
    (tensorEquiv _ _).symm (tensorEquiv _ _).symm (tensorEquiv _ _).symm
    (tensorEquiv_symm_mapHom S _) (tensorEquiv_symm_mapHom S _))

end Presented

theorem SES.shortExact {f : X ⟶ Y} {g : Y ⟶ Z} (h : SES f g) :
    ShortExact f.lin g.lin :=
  (Presented.ses_iff ..).mp h

theorem ShortExact.ses {f : X ⟶ Y} {g : Y ⟶ Z} (h : ShortExact f.lin g.lin) :
    SES f g :=
  (Presented.ses_iff ..).mpr h

theorem Pmono.injective {f : X ⟶ Y} (h : Pmono f) : Function.Injective f.lin := h ()
theorem Pepi.surjective {f : X ⟶ Y} (h : Pepi f) : Function.Surjective f.lin := h ()

namespace Presented

variable {f : X ⟶ Y} {g : Y ⟶ Z}

theorem adMono_iff : AdMono f ↔ Function.Injective f.lin := by
  refine ⟨fun h => h.inj.injective, fun hf => ?_⟩
  have : Module.FinitePresentation R (Y ⧸ LinearMap.range f.lin) := by
    refine Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _) ?_
    rw [Submodule.ker_mkQ]
    exact Module.Finite.iff_fg.mp inferInstance
  obtain ⟨Z, ⟨e⟩⟩ := exists_equiv (Y ⧸ LinearMap.range f.lin) (R := R)
  refine ⟨Z, ofLinear (e.symm.toLinearMap.comp (Submodule.mkQ _)), ShortExact.ses ?_⟩
  exact (ShortExact.mkQ hf).of_equiv (LinearEquiv.refl R X) (LinearEquiv.refl R Y) e (fun _ => rfl)
    (fun _ => e.apply_symm_apply _)

theorem adEpi_iff : AdEpi g ↔
    Function.Surjective g.lin ∧ Module.FinitePresentation R (LinearMap.ker g.lin) := by
  constructor
  · rintro ⟨X, f, h⟩
    exact ⟨h.shortExact.surj, .of_equiv h.shortExact.kerEquiv⟩
  · rintro ⟨hg, _⟩
    obtain ⟨X, ⟨e⟩⟩ := exists_equiv (LinearMap.ker g.lin) (R := R)
    refine ⟨X, ofLinear ((LinearMap.ker g.lin).subtype.comp e.toLinearMap),
      ShortExact.ses ?_⟩
    exact (ShortExact.subtype hg).of_equiv e (LinearEquiv.refl R Y) (LinearEquiv.refl R Z)
      (fun _ => rfl) (fun _ => rfl)

theorem adEpi_iff_of_noetherian [IsNoetherianRing R] :
    AdEpi g ↔ Function.Surjective g.lin :=
  adEpi_iff.trans (and_iff_left (Module.finitePresentation_of_finite ..))

def biprodData (e : Z ≃ₗ[R] X × Y) : BiprodData X Y Z where
  inl := ofLinear (e.symm.toLinearMap.comp (LinearMap.inl R X Y))
  inr := ofLinear (e.symm.toLinearMap.comp (LinearMap.inr R X Y))
  fst := ofLinear ((LinearMap.fst R X Y).comp e.toLinearMap)
  snd := ofLinear ((LinearMap.snd R X Y).comp e.toLinearMap)
  inl_fst := by ext; simp
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp
  total := by ext; simp [← map_add]

instance : HasBinaryBiproducts (Presented R) := by
  constructor
  intro X Y
  obtain ⟨Z, ⟨e⟩⟩ := exists_equiv (X × Y) (R := R)
  exact (biprodData e).hasBinaryBiproduct

instance : IsExact (Presented R) where
  zero := inferInstance
  biprods := inferInstance
  comp_mono hf hg := adMono_iff.mpr ((adMono_iff.mp hg).comp (adMono_iff.mp hf))
  comp_epi hf hg := by
    rw [adEpi_iff] at *
    exact ⟨hg.1.comp hf.1, fp_ker_comp hf.1 hf.2 hg.2⟩

theorem lin_lin (g : Y ⟶ Z) (f : X ⟶ Y) (x : X) :
    g.lin (f.lin x) = (f ≫ g).lin x := rfl

end Presented

namespace BiprodData

open Presented

variable (b : BiprodData X Y Z)

def linEquiv : Z ≃ₗ[R] X × Y :=
  LinearEquiv.ofLinearMap (b.fst.lin.prod b.snd.lin) (b.inl.lin.coprod b.inr.lin)
    (by
      apply LinearMap.ext
      rintro ⟨x, y⟩
      simp [lin_lin, -lin_comp])
    (congrArg Hom.lin b.total)

theorem linEquiv_apply (z : Z) : b.linEquiv z = (b.fst.lin z, b.snd.lin z) := rfl
theorem linEquiv_symm_apply (p : X × Y) :
    b.linEquiv.symm p = b.inl.lin p.1 + b.inr.lin p.2 := rfl

end BiprodData

namespace Presented

section

variable (R) (M : Type) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M]

@[no_expose]
def ofModule : Presented R := (exists_equiv M).choose

@[no_expose]
def ofModuleEquiv : ofModule R M ≃ₗ[R] M := (exists_equiv M).choose_spec.some

end

section

variable {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup P] [Module R P]
variable (e : X ≃ₗ[R] M) (d : Y ≃ₗ[R] N) (c : Z ≃ₗ[R] P)

def twist (f : M →ₗ[R] N) : X ⟶ Y :=
  ofLinear (d.symm.toLinearMap.comp (f.comp e.toLinearMap))

@[simp] theorem equiv_twist (f : M →ₗ[R] N) (x : X) :
    d ((twist e d f).lin x) = f (e x) :=
  d.apply_symm_apply _

@[simp] theorem twist_symm (f : M →ₗ[R] N) (m : M) :
    (twist e d f).lin (e.symm m) = d.symm (f m) := d.injective (by simp)

theorem twist_id : twist e e LinearMap.id = 𝟙 _ := by
  ext; apply e.injective; simp

theorem twist_add (f g : M →ₗ[R] N) : twist e d (f + g) = twist e d f + twist e d g := by
  ext; apply d.injective; simp

theorem twist_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    twist e c (g.comp f) = twist e d f ≫ twist d c g := by
  ext; apply c.injective; simp

theorem ses_twist (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    SES (twist e d f) (twist d c g) ↔ ShortExact f g :=
  (ses_iff ..).trans <| shortExact_iff_of_equiv e d c (equiv_twist _ _ _) (equiv_twist _ _ _)

end

section
variable {C : Type*} [Category* C]
variable {F G : C ⥤ Presented R}

def natTransMk (f : (i : C) → F.obj i →ₗ[R] G.obj i)
    (h : ∀ ⦃i j : C⦄ (t : i ⟶ j) x, f j ((F.map t).lin x) = (G.map t).lin (f i x)) :
    F ⟶ G where
  app i := ofLinear (f i)
  naturality _ _ t := hom_ext (LinearMap.ext (h t))

def natIsoMk (e : (i : C) → F.obj i ≃ₗ[R] G.obj i)
    (h : ∀ ⦃i j : C⦄ (t : i ⟶ j) x, e j ((F.map t).lin x) = (G.map t).lin (e i x)) :
    F ≅ G :=
  NatIso.ofComponents (fun i => isoMk (e i)) fun t => hom_ext (LinearMap.ext (h t))

end

/-! ### Scalar multiplication -/

def scalar (r : R) (X : Presented R) : X ⟶ X :=
  ofLinear (r • LinearMap.id)

@[simp] theorem scalar_apply (r : R) (x : X) : (scalar r X).lin x = r • x := rfl

@[reassoc] theorem scalar_comm (r : R) (f : X ⟶ Y) :
    scalar r X ≫ f = f ≫ scalar r Y := by
  ext; simp

theorem scalar_one : scalar 1 X = 𝟙 X := by
  ext; simp

theorem scalar_mul (r s : R) : scalar (r * s) X = scalar s X ≫ scalar r X := by
  ext; exact mul_smul _ _ _

@[simp] theorem mapHom_scalar (φ : R →+* S) (r : R) :
    mapHom φ (scalar r X) = scalar (φ r) (X.map φ) := by
  apply hom_ext
  refine X.ext_unit _ _ ?_
  simp

def scalarIso (r : Rˣ) (X : Presented R) : X ≅ X where
  hom := scalar (r : R) X
  inv := scalar ((r⁻¹ : Rˣ) : R) X
  hom_inv_id := by rw [← scalar_mul, Units.inv_mul, scalar_one]
  inv_hom_id := by rw [← scalar_mul, Units.mul_inv, scalar_one]

theorem scalar_isIso {r : R} (h : IsUnit r) (X : Presented R) : IsIso (scalar r X) :=
  (scalarIso h.unit X).isIso_hom

variable {C : Type*} [Category* C]

def scalarNat (r : R) (F : C ⥤ Presented R) : F ⟶ F where
  app i := scalar r (F.obj i)
  naturality _ _ _ := (scalar_comm _ _).symm

def scalarNatIso (r : Rˣ) (F : C ⥤ Presented R) : F ≅ F :=
  NatIso.ofComponents (fun i => scalarIso r (F.obj i)) fun _ => (scalar_comm _ _).symm

end Presented

/-! ### Finite restrictions -/

/-- Finite presentation as module. -/
def ModuleFP (φ : R →+* S) : Prop :=
  letI := φ.toAlgebra
  Module.FinitePresentation R S

namespace ModuleFP

theorem algebraMap [Algebra R S] [Module.FinitePresentation R S] :
    ModuleFP (algebraMap R S) := by
  unfold ModuleFP
  rwa [toAlgebra_algebraMap]

theorem of_finite [IsNoetherianRing R] {φ : R →+* S} (h : φ.Finite) :
    ModuleFP φ :=
  letI := φ.toAlgebra
  (Module.finitePresentation_iff_finite R S).mpr h

theorem of_surjective [IsNoetherianRing R] {φ : R →+* S} (h : Function.Surjective φ) :
    ModuleFP φ :=
  of_finite (.of_surjective _ h)

end ModuleFP

namespace Presented

variable (φ : R →+* S) (h : ModuleFP φ)

open scoped Scalars in
private theorem fp_restrict (h : ModuleFP φ) (M : Presented S) :
    letI := φ.toAlgebra
    Module.FinitePresentation R M :=
  letI := φ.toAlgebra
  have : Module.FinitePresentation R S := h
  Module.FinitePresentation.trans R M S

open scoped Scalars in
@[no_expose] def restrict (φ : R →+* S) (h : ModuleFP φ) : Presented S ⥤ Presented R :=
  letI := φ.toAlgebra
  haveI : ∀ M : Presented S, Module.FinitePresentation R M := fp_restrict φ h
  { obj M := ofModule R M
    map f := twist (ofModuleEquiv ..) (ofModuleEquiv ..) (f.lin.restrictScalars R)
    map_id _ := twist_id _
    map_comp f g := twist_comp _ _ _ (f.lin.restrictScalars R) (g.lin.restrictScalars R) }

open scoped Scalars

private def restrictEquivAux (M : Presented S) :
    letI := φ.toAlgebra
    (restrict φ h).obj M ≃ₗ[R] M :=
  letI := φ.toAlgebra
  have : Module.FinitePresentation R M := fp_restrict φ h M
  ofModuleEquiv R M

@[no_expose] def restrictEquiv (M : Presented S) : (restrict φ h).obj M ≃+ M :=
  letI := φ.toAlgebra
  (restrictEquivAux φ h M).toAddEquiv

variable {M N P : Presented S}

@[simp] theorem restrictEquiv_smul (r : R) (x : (restrict φ h).obj M) :
    restrictEquiv φ h M (r • x) = φ r • restrictEquiv φ h M x :=
  (restrictEquivAux φ h M).map_smul r x

theorem restrictEquiv_symm_smul (r : R) (x : M) :
    (restrictEquiv φ h M).symm (φ r • x) = r • (restrictEquiv φ h M).symm x :=
  (restrictEquivAux φ h M).symm.map_smul r x

@[simp] theorem restrictEquiv_map (f : M ⟶ N) (x : (restrict φ h).obj M) :
    restrictEquiv φ h N (((restrict φ h).map f).lin x) =
      f.lin (restrictEquiv φ h M x) :=
  letI := φ.toAlgebra
  equiv_twist (restrictEquivAux φ h M) (restrictEquivAux φ h N)
    (f.lin.restrictScalars R) x

@[simp] theorem restrict_map_symm (f : M ⟶ N) (x : M) :
    ((restrict φ h).map f).lin ((restrictEquiv φ h M).symm x) =
      (restrictEquiv φ h N).symm (f.lin x) :=
  (restrictEquiv φ h N).injective (by simp)

def restrictLinearEquiv [Algebra R S] (h : ModuleFP (algebraMap R S))
    (M : Presented S) : (restrict (algebraMap R S) h).obj M ≃ₗ[R] M :=
  (restrictEquiv _ h M).toLinearEquiv (restrictEquiv_smul _ h)

instance : (restrict φ h).Additive where
  map_add {M N} f g := by ext; apply (restrictEquiv φ h N).injective; simp

@[simp] theorem ses_restrict (f : M ⟶ N) (g : N ⟶ P) :
    SES ((restrict φ h).map f) ((restrict φ h).map g) ↔ SES f g := by
  rw [ses_iff, ses_iff]
  exact shortExact_iff_of_equiv (restrictEquiv φ h M) (restrictEquiv φ h N)
    (restrictEquiv φ h P) (restrictEquiv_map φ h f) (restrictEquiv_map φ h g)

theorem isExactFn_restrict : IsExactFn (restrict φ h) where
  add := inferInstance
  map s := (ses_restrict ..).mpr s

instance : (restrict φ h).Faithful where
  map_injective {M N f g} e := by
    ext m
    apply (restrictEquiv φ h N).symm.injective
    rw [← restrict_map_symm, ← restrict_map_symm, e]

theorem full_restrict (hφ : Function.Surjective φ) : (restrict φ h).Full := by
  constructor
  intro M N f
  let e := restrictEquiv φ h
  let g : M →ₗ[S] N := {
    toFun := fun x => e N (f.lin ((e M).symm x))
    map_add' := by simp
    map_smul' := by
      intro s x
      obtain ⟨r, rfl⟩ := hφ s
      simp [e, restrictEquiv_symm_smul] }
  refine ⟨ofLinear g, ?_⟩
  ext x
  apply (e N).injective
  simp [e, g]

theorem surjective_unit (hφ : Function.Surjective φ) (X : Presented R) :
    Function.Surjective (X.unit φ) := by
  intro y
  obtain ⟨a, rfl⟩ := (X.map φ).surjective_proj y
  choose b hb using fun j => hφ (a j)
  exact ⟨_, (unit_proj φ b).trans (congrArg _ (funext hb))⟩

variable {T : Type} [CommRing T]

theorem ker_unit_le (ψ : S →+* T) (θ : R →+* T) (hθ : θ = ψ.comp φ) :
    LinearMap.ker (X.unit φ) ≤ LinearMap.ker (X.unit θ) := by
  subst θ
  intro x hx
  rw [LinearMap.mem_ker] at hx ⊢
  rw [unit_comp, hx, map_zero]

theorem ker_unit_quotient (I : Ideal R) :
    LinearMap.ker (X.unit (Ideal.Quotient.mk I)) = I • ⊤ := by
  change LinearMap.ker (X.unit (algebraMap R (R ⧸ I))) = _
  rw [← LinearMap.ker_tensorProductMk]
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  rw [← (X.tensorEquiv (R ⧸ I)).symm.injective.eq_iff,
    map_zero, tensorEquiv_symm_unit]
  rfl

theorem ker_unit (hφ : Function.Surjective φ) :
    LinearMap.ker (X.unit φ) = RingHom.ker φ • ⊤ := by
  rw [← ker_unit_quotient]
  let e := RingHom.quotientKerEquivOfSurjective hφ
  have he (r : R) : e (Ideal.Quotient.mk _ r) = φ r := rfl
  exact le_antisymm
    (ker_unit_le _ e.symm _ (RingHom.ext (fun r => e.injective
      ((he r).trans (e.apply_symm_apply _).symm))))
    (ker_unit_le _ e _ (RingHom.ext (fun r => (he r).symm)))

theorem bijective_unit (hφ : Function.Surjective φ)
    (hX : RingHom.ker φ ≤ Module.annihilator R X) :
    Function.Bijective (X.unit φ) := by
  refine ⟨?_, surjective_unit φ hφ X⟩
  rw [← LinearMap.ker_eq_bot, ker_unit φ hφ, eq_bot_iff, Submodule.smul_le]
  exact fun _ hr x _ => Module.mem_annihilator.mp (hX hr) x

def restrictUnit : 𝟭 (Presented R) ⟶ baseChange φ ⋙ restrict φ h :=
  natTransMk (fun X => show X →ₗ[R] (restrict φ h).obj (X.map φ) from {
    toFun := fun x => (restrictEquiv φ h _).symm (X.unit φ x)
    map_add' := by simp
    map_smul' := by simp [restrictEquiv_symm_smul] })
    (by
      intro X Y f x
      change (restrictEquiv φ h _).symm (Y.unit φ (f.lin x)) =
        ((restrict φ h).map (mapHom φ f)).lin
          ((restrictEquiv φ h _).symm (X.unit φ x))
      rw [restrict_map_symm, mapHom_unit])

theorem isIso_restrictUnit (hφ : Function.Surjective φ)
    (hX : RingHom.ker φ ≤ Module.annihilator R X) :
    IsIso ((restrictUnit φ h).app X) :=
  (isIso_iff _).mpr ((restrictEquiv φ h (X.map φ)).symm.bijective.comp
    (bijective_unit φ hφ hX))

theorem ann_restrict (M : Presented S) :
    RingHom.ker φ ≤ Module.annihilator R ((restrict φ h).obj M) := by
  intro r hr
  exact Module.mem_annihilator.mpr (fun x => (restrictEquiv φ h M).injective
    (by simp [RingHom.mem_ker.mp hr]))

def restrictSemi (M : Presented S) : (restrict φ h).obj M →ₛₗ[φ] M :=
  { (restrictEquiv φ h M).toAddMonoidHom with map_smul' := restrictEquiv_smul _ _ }

def restrictCounit : restrict φ h ⋙ baseChange φ ⟶ 𝟭 _ where
  app M := ofLinear (extend _ φ (restrictSemi φ h M))
  naturality M N f := by
    apply hom_ext
    refine ext_unit ((restrict φ h).obj M) φ _ ?_
    intro x
    change (extend _ φ (restrictSemi φ h N))
        ((mapHom φ ((restrict φ h).map f)).lin _) =
      f.lin ((extend _ φ (restrictSemi φ h M)) _)
    rw [mapHom_unit, extend_unit, extend_unit]
    exact restrictEquiv_map ..

theorem restrictCounit_unit (x : (restrict φ h).obj M) :
    ((restrictCounit φ h).app M).lin (unit _ φ x) = restrictEquiv φ h M x :=
  extend_unit _ φ (restrictSemi φ h M) x

theorem isIso_restrictCounit (hφ : Function.Surjective φ) :
    IsIso (restrictCounit φ h) := by
  suffices ∀ M, IsIso ((restrictCounit φ h).app M) from NatIso.isIso_of_isIso_app _
  intro M
  rw [isIso_iff]
  have e : ((restrictCounit φ h).app M).lin ∘ unit _ φ = restrictEquiv φ h M :=
    funext (restrictCounit_unit φ h)
  have : Function.Bijective (((restrictCounit φ h).app M).lin ∘ unit _ φ) :=
    e ▸ (restrictEquiv φ h M).bijective
  exact ⟨this.injective.of_comp_right (surjective_unit φ hφ _), this.surjective.of_comp⟩

end Presented
end
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
