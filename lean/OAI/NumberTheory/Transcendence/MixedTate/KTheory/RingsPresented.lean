module
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Module.FinitePresentation

/-!
# Presented modules with strict change of scalars

For strict presheaves in the K-theory construction, `Presented R` models the category of
finitely presented `R`-modules: the usual modules given by a finite presentation matrix
and the usual linear maps. With chosen presentations, applying a ring map
`R → S` to the matrix gives strict functoriality of scalar extension.

The slightly unusual field storing relation coefficients is a technicality for definitionally
strict basechange on free modules. We store each coefficient `r : R` by its evaluation
on tests `R → Prop`. This representation permits a definition of `free` where the test on
a (nonexistent) coefficient reduces to `False`, even after applying a ring homomorphism.

Here, as throughout this K-theory development, modules can be taken in `Type`.
-/

noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

public section

/-- A finite presentation: `m` generators, `n` relations. -/
structure Presented (R : Type) [CommRing R] where
  m : ℕ
  n : ℕ
  test (i : Fin n) (j : Fin m) (p : R → Prop) : Prop
  rep (i : Fin n) (j : Fin m) : ∃ r : R, ∀ p, test i j p = p r

namespace Presented

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T]

def rel (X : Presented R) (i : Fin X.n) (j : Fin X.m) : R :=
  (X.rep i j).choose

theorem test_eq (X : Presented R) (i : Fin X.n) (j : Fin X.m) (p : R → Prop) :
    X.test i j p = p (X.rel i j) :=
  (X.rep i j).choose_spec _

@[expose]
def ofRelations {m n : ℕ} (f : Fin n → Fin m → R) : Presented R where
  m := m
  n := n
  test i j p := p (f i j)
  rep i j := ⟨f i j, fun _ => rfl⟩

theorem rel_ofRelations {m n : ℕ} (f : Fin n → Fin m → R) : (ofRelations f).rel = f := by
  funext i j
  exact (test_eq _ i j (· = f i j)).mp rfl

@[expose, implicit_reducible]
def free (R : Type) [CommRing R] (m : ℕ) : Presented R where
  m := m
  n := 0
  test _ _ _ := False
  rep i := Fin.elim0 i

@[expose, implicit_reducible]
def map (φ : R →+* S) (X : Presented R) : Presented S where
  m := X.m
  n := X.n
  test i j p := X.test i j (p ∘ φ)
  rep i j := ⟨φ (X.rel i j), fun _ => test_eq X i j (_ ∘ φ)⟩

theorem rel_map (φ : R →+* S) (X : Presented R) (i : Fin X.n) (j : Fin X.m) :
    (X.map φ).rel i j = φ (X.rel i j) := by
  apply (test_eq (X.map φ) i j (· = φ (X.rel i j))).mp
  exact (test_eq X i j ((· = φ (X.rel i j)) ∘ φ)).mpr rfl

variable (X : Presented R)

def Carrier : Type := (Fin X.m → R) ⧸ Submodule.span R (Set.range X.rel)

instance : CoeSort (Presented R) Type := ⟨Carrier⟩
@[no_expose] instance : AddCommGroup X := by unfold Carrier; infer_instance
@[no_expose] instance : Module R X :=
  Submodule.Quotient.module (Submodule.span R (Set.range X.rel))

def proj : (Fin X.m → R) →ₗ[R] X := Submodule.mkQ _

theorem surjective_proj : Function.Surjective X.proj := Submodule.mkQ_surjective _

theorem ker_proj : LinearMap.ker X.proj = Submodule.span R (Set.range X.rel) :=
  Submodule.ker_mkQ _

instance : Module.FinitePresentation R X :=
  Module.finitePresentation_of_surjective _ X.surjective_proj (X.ker_proj ▸
    Submodule.fg_span (Set.finite_range _))

set_option backward.isDefEq.respectTransparency false in
theorem exists_equiv (M : Type) [AddCommGroup M] [Module R M] [Module.FinitePresentation R M] :
    ∃ Y : Presented R, Nonempty (Y ≃ₗ[R] M) := by
  obtain ⟨m, K, e, h⟩ := Module.FinitePresentation.exists_fin R M
  obtain ⟨n, f, hf⟩ := Submodule.fg_iff_exists_fin_generating_family.mp h
  let Y := ofRelations f
  have hY : Submodule.span R (Set.range Y.rel) = K := by
    rw [show Y.rel = f from rel_ofRelations _]
    exact hf
  clear hf
  subst K
  exact ⟨Y, ⟨e.symm⟩⟩

@[expose]
def gen (j : Fin X.m) : X := X.proj (Pi.single j 1)

theorem proj_eq (a : Fin X.m → R) : X.proj a = ∑ j, a j • X.gen j := by
  simp only [gen, ← map_smul, ← map_sum, ← Pi.single_smul, smul_eq_mul, mul_one,
    Finset.univ_sum_single]

theorem rel_gen (i : Fin X.n) : ∑ j, X.rel i j • X.gen j = 0 := by
  rw [← X.proj_eq, ← LinearMap.mem_ker, X.ker_proj]
  exact Submodule.subset_span (Set.mem_range_self i)

theorem ext_gen {N : Type} [AddCommGroup N] [Module S N] {φ : R →+* S}
    {f g : X →ₛₗ[φ] N} (h : ∀ j, f (X.gen j) = g (X.gen j)) : f = g := by
  apply LinearMap.ext
  intro x
  obtain ⟨a, rfl⟩ := X.surjective_proj x
  simp only [X.proj_eq, map_sum, LinearMap.map_smulₛₗ, h]

section

variable {N : Type} [AddCommGroup N] [Module R N]
variable (v : Fin X.m → N) (h : ∀ i, ∑ j, X.rel i j • v j = 0)

include h in
def lift : X →ₗ[R] N :=
  (Submodule.span R (Set.range X.rel)).liftQ (Fintype.linearCombination R v) <| by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, Fintype.linearCombination_apply, h]

@[simp] theorem lift_gen (j : Fin X.m) : X.lift v h (X.gen j) = v j := by
  change Fintype.linearCombination R v (Pi.single j 1) = _
  simp [Fintype.linearCombination_apply, Pi.single_apply]

end

variable (φ : R →+* S) (ψ : S →+* T)

theorem exists_unit :
    ∃ f : X →ₛₗ[φ] X.map φ, ∀ j, f (X.gen j) = (X.map φ).gen j := by
  let := Module.compHom (X.map φ) φ
  have h : ∀ i, ∑ j, X.rel i j • (X.map φ).gen j = 0 := by
    intro i
    change ∑ j, φ (X.rel i j) • (X.map φ).gen j = 0
    simp only [← rel_map]
    exact rel_gen ..
  let f := X.lift _ h
  exact ⟨⟨f.toAddHom, fun _ _ => f.map_smul ..⟩, X.lift_gen _ h⟩

def unit : X →ₛₗ[φ] X.map φ :=
  (X.exists_unit φ).choose

@[simp] theorem unit_gen (j : Fin X.m) : X.unit φ (X.gen j) = (X.map φ).gen j :=
  (X.exists_unit φ).choose_spec _

theorem unit_id (x : X) : X.unit (.id _) x = x :=
  DFunLike.congr_fun (show X.unit (.id _) = LinearMap.id from
    X.ext_gen (X.unit_gen _)) x

theorem unit_comp (x : X) :
    X.unit (ψ.comp φ) x = (X.map φ).unit ψ (X.unit φ x) := by
  let : RingHomCompTriple φ ψ (ψ.comp φ) := ⟨rfl⟩
  let g : X →ₛₗ[ψ.comp φ] X.map (ψ.comp φ) := ((X.map φ).unit ψ).comp (X.unit φ)
  have h : X.unit (ψ.comp φ) = g := by
    apply X.ext_gen
    intro j
    change _ = (X.map φ).unit ψ (X.unit φ (X.gen j))
    rw [unit_gen, unit_gen, unit_gen]
    rfl
  exact DFunLike.congr_fun h x

section
variable {N : Type} [AddCommGroup N]

theorem ext_unit [Module T N] {f g : X.map φ →ₛₗ[ψ] N}
    (h : ∀ x, f (X.unit φ x) = g (X.unit φ x)) : f = g :=
  (X.map φ).ext_gen (fun j => by simpa only [unit_gen] using h (X.gen j))

variable [Module S N] (f : X →ₛₗ[φ] N)

def extend : X.map φ →ₗ[S] N :=
  (X.map φ).lift (fun j => f (X.gen j)) (fun i => by
    have h := congrArg f (X.rel_gen i)
    rw [map_zero, map_sum] at h
    simpa only [rel_map, LinearMap.map_smulₛₗ] using! h)

@[simp] theorem extend_unit (x : X) : X.extend φ f (X.unit φ x) = f x := by
  have h : (X.extend φ f).comp (X.unit φ) = f := by
    exact X.ext_gen (by simp [extend])
  exact DFunLike.congr_fun h x

end

/-! ### Category -/

structure Hom (X Y : Presented R) where
  lin : X →ₗ[R] Y

instance : SmallCategory (Presented R) where
  Hom := Hom
  id _ := ⟨.id⟩
  comp f g := ⟨g.lin.comp f.lin⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

variable {X} {Y Z : Presented R}

@[expose]
def ofLinear (f : X →ₗ[R] Y) : X ⟶ Y := ⟨f⟩

@[simp] theorem lin_ofLinear (f : X →ₗ[R] Y) : (ofLinear f).lin = f := rfl
@[simp] theorem ofLinear_lin (f : X ⟶ Y) : ofLinear f.lin = f := rfl

@[expose]
def homEquiv : (X ⟶ Y) ≃ (X →ₗ[R] Y) :=
  ⟨Hom.lin, ofLinear, fun _ => rfl, fun _ => rfl⟩

@[ext] theorem hom_ext {f g : X ⟶ Y} (h : f.lin = g.lin) : f = g :=
  homEquiv.injective h

@[simp] theorem lin_id : (𝟙 X : X ⟶ X).lin = LinearMap.id := rfl
@[simp] theorem lin_comp (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).lin = g.lin.comp f.lin := rfl

instance : Preadditive (Presented R) where
  homGroup _ _ := homEquiv.addCommGroup
  add_comp _ _ _ _ _ _ := hom_ext (LinearMap.comp_add ..)
  comp_add _ _ _ _ _ _ := rfl

@[simp] theorem lin_zero : (0 : X ⟶ Y).lin = 0 := rfl
@[simp] theorem lin_add (f g : X ⟶ Y) : (f + g).lin = f.lin + g.lin := rfl

@[simp] theorem lin_neg (f : X ⟶ Y) : (-f).lin = -f.lin := rfl
@[simp] theorem lin_sub (f g : X ⟶ Y) : (f - g).lin = f.lin - g.lin := rfl

@[expose]
def realize (R : Type) [CommRing R] : Presented R ⥤ ModuleCat.{0} R where
  obj X := .of R X
  map f := ModuleCat.ofHom f.lin
  map_id _ := rfl
  map_comp _ _ := rfl

def fullyFaithfulRealize : (realize R).FullyFaithful where
  preimage f := ofLinear f.hom
  map_preimage _ := rfl
  preimage_map _ := rfl

instance : (realize R).Full := fullyFaithfulRealize.full
instance : (realize R).Faithful := fullyFaithfulRealize.faithful
instance : (realize R).Additive where
  map_add := by intros; rfl

@[expose]
def isoMk (e : X ≃ₗ[R] Y) : X ≅ Y where
  hom := ofLinear e.toLinearMap
  inv := ofLinear e.symm.toLinearMap
  hom_inv_id := by ext; simp
  inv_hom_id := by ext; simp

@[expose]
def asLinearEquiv (e : X ≅ Y) : X ≃ₗ[R] Y :=
  ((realize R).mapIso e).toLinearEquiv

theorem isIso_iff (f : X ⟶ Y) : IsIso f ↔ Function.Bijective f.lin :=
  ⟨fun _ => (asLinearEquiv (asIso f)).bijective,
    fun h => (isoMk (LinearEquiv.ofBijective f.lin h)).isIso_hom⟩

/-! ### Change of scalars -/

def mapHom (f : X ⟶ Y) : X.map φ ⟶ Y.map φ :=
  ofLinear (X.extend φ ((Y.unit φ).comp f.lin))

@[simp] theorem mapHom_unit (f : X ⟶ Y) (x : X) :
    (mapHom φ f).lin (X.unit φ x) = Y.unit φ (f.lin x) :=
  X.extend_unit ..

@[expose, implicit_reducible]
def baseChange : Presented R ⥤ Presented S where
  obj := map φ
  map := mapHom φ
  map_id _ := hom_ext (ext_unit _ _ _ (by simp))
  map_comp _ _ := hom_ext (ext_unit _ _ _ (by simp))

@[simp] theorem baseChange_obj (X : Presented R) :
    (baseChange φ).obj X = X.map φ := rfl
@[simp] theorem baseChange_map (f : X ⟶ Y) :
    (baseChange φ).map f = mapHom φ f := rfl

instance : (baseChange φ).Additive where
  map_add {X Y} f g := by
    change mapHom φ (f + g) = mapHom φ f + mapHom φ g
    exact hom_ext (ext_unit _ _ _ (by simp))

set_option backward.isDefEq.respectTransparency false in
theorem mapHom_id (f : X ⟶ Y) : mapHom (.id _) f = f := by
  apply hom_ext
  exact X.ext_unit (.id _) _ (fun x => by rw [mapHom_unit, unit_id, unit_id]; rfl)

theorem mapHom_comp (f : X ⟶ Y) : mapHom (ψ.comp φ) f = mapHom ψ (mapHom φ f) := by
  apply hom_ext
  refine X.ext_unit (ψ.comp φ) _ (fun x => ?_)
  rw [mapHom_unit, unit_comp, unit_comp]
  have h := mapHom_unit ψ (mapHom φ f) (X.unit φ x)
  rw [mapHom_unit φ f] at h
  exact h.symm

theorem baseChange_id : baseChange (RingHom.id R) = 𝟭 _ :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (mapHom_id f))

theorem baseChange_comp : baseChange (ψ.comp φ) = baseChange φ ⋙ baseChange ψ :=
  Functor.hext (fun _ => rfl) (fun _ _ f => heq_of_eq (mapHom_comp _ _ f))

/-! ### Identification with tensor product -/

namespace Scalars

/-- Restriction of scalars on modules with presentations, analogous to
`ModuleCat.Algebra` for bundled modules.

Like `ModuleCat.Algebra`, this is scoped: beware for instance that the action of `ℤ`
defined by restriction may differ definitionally from that defined on any abelian group.
Intended especially with an abstract scalar ring `R`. -/
scoped instance (priority := low) [Algebra R S] (M : Presented S) : Module R M :=
  Module.compHom _ (algebraMap R S)

scoped instance [Algebra R S] (M : Presented S) : IsScalarTower R S M where
  smul_assoc r s x := by rw [Algebra.smul_def, mul_smul]; rfl

end Scalars

section

open scoped Scalars TensorProduct

variable (S X) [Algebra R S]

@[expose]
def unitLinear : X →ₗ[R] X.map (algebraMap R S) :=
  { (X.unit (algebraMap R S)).toAddHom with
    map_smul' := (X.unit (algebraMap R S)).map_smul' }

@[simp] theorem unitLinear_apply (x : X) :
    X.unitLinear S x = X.unit (algebraMap R S) x := rfl

theorem isBaseChange_unitLinear : IsBaseChange S (X.unitLinear S) := by
  let f := LinearMap.liftBaseChange S (X.unitLinear S)
  have hf (s : S) (x : X) : f (s ⊗ₜ[R] x) = s • X.unit (algebraMap R S) x :=
    LinearMap.liftBaseChange_tmul ..
  let j : X →ₛₗ[algebraMap R S] S ⊗[R] X :=
    { (TensorProduct.mk R S X 1).toAddHom with
      map_smul' := fun r x => by
        rw [IsScalarTower.algebraMap_smul]
        exact (TensorProduct.mk R S X 1).map_smul r x }
  let g := X.extend (algebraMap R S) j
  have hg (x : X) : g (X.unit (algebraMap R S) x) = (1 : S) ⊗ₜ[R] x :=
    X.extend_unit ..
  have h₁ : f.comp g = LinearMap.id :=
    X.ext_unit _ _ (fun x => by rw [LinearMap.comp_apply, hg, hf, one_smul, LinearMap.id_apply])
  have h₂ : g.comp f = LinearMap.id :=
    TensorProduct.AlgebraTensorModule.ext (fun s x => by
      rw [LinearMap.comp_apply, hf, map_smul, hg, TensorProduct.smul_tmul', smul_eq_mul,
        mul_one, LinearMap.id_apply])
  exact IsBaseChange.of_equiv (LinearEquiv.ofLinearMap f g h₁ h₂)
    (fun x => (hf 1 x).trans (one_smul ..))

def tensorEquiv : S ⊗[R] X ≃ₗ[S] X.map (algebraMap R S) :=
  (X.isBaseChange_unitLinear S).equiv

@[simp] theorem tensorEquiv_tmul (s : S) (x : X) :
    X.tensorEquiv S (s ⊗ₜ[R] x) = s • X.unit (algebraMap R S) x :=
  (X.isBaseChange_unitLinear S).equiv_tmul ..

@[simp] theorem tensorEquiv_symm_unit (x : X) :
    (X.tensorEquiv S).symm (X.unit (algebraMap R S) x) = (1 : S) ⊗ₜ[R] x :=
  (X.tensorEquiv S).injective (by simp)

variable {X}

theorem mapHom_tensorEquiv (f : X ⟶ Y) (x : S ⊗[R] X) :
    (mapHom (algebraMap R S) f).lin (X.tensorEquiv S x) =
      Y.tensorEquiv S (f.lin.baseChange S x) := by
  induction x with
  | tmul s x => simp
  | add a b ha hb => simp [ha, hb]

theorem tensorEquiv_symm_mapHom (f : X ⟶ Y) (x : X.map (algebraMap R S)) :
    (Y.tensorEquiv S).symm ((mapHom (algebraMap R S) f).lin x) =
      f.lin.baseChange S ((X.tensorEquiv S).symm x) :=
  (Y.tensorEquiv S).injective (by rw [← mapHom_tensorEquiv]; simp)

end

theorem projective_map (h : Module.Projective R X) : Module.Projective S (X.map φ) := by
  let := φ.toAlgebra
  exact Module.Projective.of_equiv (X.tensorEquiv S)

/-! ### Free modules -/

variable (n : ℕ)

variable (R) in
def freeEquiv : free R n ≃ₗ[R] (Fin n → R) := by
  refine (LinearEquiv.ofBijective (free R n).proj ⟨LinearMap.ker_eq_bot.mp ?_,
    surjective_proj _⟩).symm
  rw [ker_proj, Submodule.span_eq_bot]
  rintro _ ⟨i, _⟩
  exact Fin.elim0 i

variable (R) in
theorem freeEquiv_symm_apply (a : Fin n → R) :
    (freeEquiv R n).symm a = (free R n).proj a := by
  rfl

variable (R) in
@[simp] theorem freeEquiv_symm_single (j : Fin n) :
    (freeEquiv R n).symm (Pi.single j 1) = (free R n).gen j := by
  exact freeEquiv_symm_apply ..

variable (R) in
@[simp] theorem freeEquiv_gen (j : Fin n) :
    freeEquiv R n ((free R n).gen j) = Pi.single j 1 :=
  (freeEquiv R n).symm.injective (by simp)

theorem unit_proj (a : Fin X.m → R) :
    X.unit φ (X.proj a) = (X.map φ).proj (φ ∘ a) := by
  rw [proj_eq, proj_eq]
  simp only [map_sum, LinearMap.map_smulₛₗ, unit_gen]; rfl

@[simp] theorem unit_freeEquiv_symm (a : Fin n → R) :
    (free R n).unit φ ((freeEquiv R n).symm a) = (freeEquiv S n).symm (φ ∘ a) := by
  rw [freeEquiv_symm_apply, unit_proj, freeEquiv_symm_apply]
  rfl

@[simp] theorem freeEquiv_unit (x : free R n) :
    freeEquiv S n ((free R n).unit φ x) = φ ∘ freeEquiv R n x := by
  obtain ⟨a, rfl⟩ := (freeEquiv R n).symm.surjective x
  rw [unit_freeEquiv_symm, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

instance : Module.Free R (free R n) :=
  Module.Free.of_equiv (freeEquiv R n).symm

instance : Subsingleton (free R 0) :=
  (freeEquiv R 0).injective.subsingleton

end Presented
end
end OAI.NumberTheory.Transcendence.MixedTate.KTheory
