module

public import OAI.NumberTheory.Transcendence.Groups.Group.Equations
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Rat
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# The model in the general linear group

For a set `s` of complex points in GL and a ring `R` of scalars, consider
its model over `R`, i.e. the closed subscheme defined by all the equations
over `R` vanishing on the set.

* Functor of points `modelPoints R s`.
* Coordinate ring `modelCoords R s`, as functions on `s`.
* Agreement with `rcoords` over a field of definition.
* When `s` is a subgroup defined over a field, the model over that field
  (or over a PID with that fraction field, in particular
  over ℤ when the subgroup is defined over ℚ) is itself a subgroup:
  `DefinedOver.modelSubgroup`, `DefinedOver.intModelSubgroup`.

We work via equations, algebra maps, and universal points directly; in
particular `GLRelations` is the actual kernel of substitution. See also
`Group.Localization` and `Group.Equations` e.g. for the base change
properties of this ideal.

For working with points, see also `modelPoints.exists_cover`,
`DefinedOver.exists_pair_cover` — reduction of identities (natural in
the ring) to the given complex points. In particular we can extend
multiplication laws directly to the model.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix Set
open MvPolynomial (aeval)

local notation:max "glmap " f:max => GeneralLinearGroup.map (AlgHom.toRingHom f)

variable (R : Type) [CommRing R] [Algebra R ℂ]
variable {n : Type} [DecidableEq n] [Fintype n] {s : Set (GL n ℂ)}
variable {A B : Type*} [CommRing A] [CommRing B]

/-! ## Points -/

section

variable [Algebra R A] [Algebra R B]

variable (s A) in
/-- The points satisfying all GL relations. -/
def modelPoints : Set (GL n A) :=
  {x | ∀ p ∈ GLRelations R s, aeval (glEntries x) p = 0}

theorem subset_modelPoints : s ⊆ modelPoints R s ℂ :=
  fun _ hx _ hp => hp _ hx

def modelPoints.of (x : s) : modelPoints R s ℂ :=
  ⟨x, subset_modelPoints R x.prop⟩

@[simp] theorem modelPoints.of_val (x : s) : (of R x).val = x := rfl

variable {R}

theorem mem_modelPoints {x : GL n A} :
    x ∈ modelPoints R s A ↔ ∀ p ∈ GLRelations R s, aeval (glEntries x) p = 0 :=
  Iff.rfl

theorem mem_modelPoints_int {A : Type*} [CommRing A] {x : GL n A} :
    x ∈ modelPoints ℤ s A ↔ IsModelPoint s x :=
  Iff.rfl

theorem modelPoints_mono {t : Set (GL n ℂ)} (h : s ⊆ t) :
    modelPoints R s A ⊆ modelPoints R t A :=
  fun _ hx _ hp => hx _ (GLRelations_anti h hp)

namespace modelPoints

theorem map_mem (f : A →ₐ[R] B) {x : GL n A} (hx : x ∈ modelPoints R s A) :
    glmap f x ∈ modelPoints R s B := by
  intro p hp
  rw [aeval_glEntries_map, hx p hp, map_zero]

def post (f : A →ₐ[R] B) (x : modelPoints R s A) : modelPoints R s B :=
  ⟨_, map_mem f x.prop⟩

@[simp] theorem post_val (f : A →ₐ[R] B) (x : modelPoints R s A) :
    (post f x).val = glmap f x := rfl

@[simp] theorem post_id (x : modelPoints R s A) : post (.id R A) x = x := rfl

theorem post_post {C : Type*} [CommRing C] [Algebra R C]
    (g : B →ₐ[R] C) (f : A →ₐ[R] B) (x : modelPoints R s A) :
    post g (post f x) = post (g.comp f) x := rfl

theorem mem_of_forall {ι : Type*} {g : ι → A →ₐ[R] B}
    (hg : ∀ {u v}, (∀ i, g i u = g i v) → u = v)
    {x : GL n A} (hx : ∀ i, glmap (g i) x ∈ modelPoints R s B) :
    x ∈ modelPoints R s A :=
  fun p hp => hg (fun i => by rw [← aeval_glEntries_map, hx i p hp, map_zero])

theorem map_mem_iff {f : A →ₐ[R] B} (hf : Function.Injective f) {x : GL n A} :
    glmap f x ∈ modelPoints R s B ↔ x ∈ modelPoints R s A :=
  ⟨fun hx => mem_of_forall (g := fun _ : Unit => f) (fun h => hf (h ())) (fun _ => hx), map_mem f⟩

end modelPoints

theorem modelPoints_zClosure :
    modelPoints R (zClosure s) A = modelPoints R s A := by
  unfold modelPoints
  rw [GLRelations_zClosure]

end

section

variable {K : Type} [Field K] [Algebra K ℂ] [Algebra K A]

theorem modelPoints_zClosureOver :
    modelPoints K (zClosureOver K s) A = modelPoints K s A := by
  unfold modelPoints
  rw [GLRelations_zClosureOver]

theorem modelPoints_complex :
    modelPoints K s ℂ = zClosureOver K s :=
  Set.ext (fun _ => mem_zClosureOver_iff_GLRelations.symm)

theorem ZClosed.modelPoints_complex (hs : ZClosed s) (hd : DefinedOver K s) :
    modelPoints K s ℂ = s :=
  Groups.modelPoints_complex.trans (hs.zClosureOver_eq hd)

variable (L : Type) [Field L] [Algebra L ℂ] [Algebra K L] [IsScalarTower K L ℂ]
variable [Algebra L A] [IsScalarTower K L A]

theorem DefinedOver.modelPoints_base_change (hs : DefinedOver K s) :
    modelPoints L s A = modelPoints K s A := by
  ext x
  change GLRelations L s ≤ RingHom.ker (aeval (glEntries x)) ↔ _
  rw [← hs.map_GLRelations L, Ideal.map_le_iff_le_comap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker,
    MvPolynomial.aeval_map_algebraMap, mem_modelPoints]

end

theorem modelPoints_int [Algebra ℚ A] :
    modelPoints ℤ s A = modelPoints ℚ s A :=
  Set.ext (fun _ => isModelPoint_iff)

/-! ## Coordinate algebra -/

variable (s) in
/-- Coordinate ring of the model. -/
def modelCoords : Subalgebra R (s → ℂ) :=
  Algebra.adjoin R (range fun i x => glEntries x.val i)

theorem modelCoords_fg : (modelCoords R s).FG :=
  Subalgebra.fg_def.mpr ⟨_, finite_range _, rfl⟩

instance modelCoords_finiteType : Algebra.FiniteType R (modelCoords R s) :=
  (Subalgebra.fg_iff_finiteType _).mp (modelCoords_fg R)

theorem DefinedOver.modelCoords_eq_rcoords {K : Type} [Field K] [Algebra K ℂ]
    (hs : DefinedOver K s) :
    modelCoords K s = rcoords K s :=
  (zInducing_glEntries.restrict s).adjoin_rcoords (equivariantOver_glEntries.restrict s) hs

section

variable {R} {X : Type} {S : Subalgebra R (X → ℂ)} {f : X → GL n ℂ}
variable (hf : ∀ a, (fun x => glEntries (f x) a) ∈ S)

/-- Build a GL-valued function as a GL with entries in a given function algebra. -/
def glOfEntries (S : Subalgebra R (X → ℂ)) (f : X → GL n ℂ)
    (h : ∀ a, (fun x => glEntries (f x) a) ∈ S) : GL n S where
  val := Matrix.of fun i j => ⟨_, h (false,i,j)⟩
  inv := Matrix.of fun i j => ⟨_, h (true,i,j)⟩
  val_inv := by
    ext i j x
    let e := ((Pi.evalAlgHom R _ x).comp S.val).mapMatrix (m := n)
    change e (_ * _) i j = e 1 i j
    rw [map_mul, map_one]
    exact congrFun (congrFun (f x).val_inv i) j
  inv_val := by
    ext i j x
    let e := ((Pi.evalAlgHom R _ x).comp S.val).mapMatrix (m := n)
    change e (_ * _) i j = e 1 i j
    rw [map_mul, map_one]
    exact congrFun (congrFun (f x).inv_val i) j

theorem map_glOfEntries (x : X) :
    glmap ((Pi.evalAlgHom R _ x).comp S.val) (glOfEntries S f hf) = f x := rfl

theorem glEntries_glOfEntries (a) :
    glEntries (glOfEntries S f hf) a = ⟨_, hf a⟩ := by
  obtain ⟨b, i, j⟩ := a
  cases b <;> rfl

end

namespace modelCoords

def point (x : s) : modelCoords R s →ₐ[R] ℂ :=
  (Pi.evalAlgHom R _ x).comp (modelCoords R s).val

variable {R} in
@[simp] theorem point_apply (x : s) (f : modelCoords R s) :
    point R x f = f.val x := rfl

variable {R} in
theorem point_ext {f g : modelCoords R s} (h : ∀ x, point R x f = point R x g) :
    f = g := Subtype.ext (funext h)

variable (s)

/-- Generic element. -/
def gl : GL n (modelCoords R s) :=
  glOfEntries (modelCoords R s) Subtype.val fun _ => Algebra.subset_adjoin (mem_range_self _)

def subst : MvPolynomial (Bool × n × n) R →ₐ[R] modelCoords R s :=
  aeval (glEntries (gl R s))

variable {R s}

@[simp] theorem point_gl (x : s) : glmap (point R x) (gl R s) = x := rfl

@[simp] theorem glEntries_val (i) (x : s) :
    (glEntries (gl R s) i).val x = glEntries x.val i := by
  erw [gl, glEntries_glOfEntries]

@[simp] theorem subst_val (p : MvPolynomial (Bool × n × n) R) (x : s) :
    (subst R s p).val x = aeval (glEntries x.val) p :=
  (aeval_glEntries_map (point R x) (gl R s) p).symm

variable (R s)

theorem ker_subst : RingHom.ker (subst R s) = GLRelations R s := by
  ext p
  simp only [RingHom.mem_ker, mem_GLRelations, Subtype.ext_iff,
    funext_iff, subst_val, Subalgebra.coe_zero, Pi.zero_apply, Subtype.forall]

theorem adjoin_glEntries :
    Algebra.adjoin R (range (glEntries (gl R s))) = ⊤ := by
  apply Subalgebra.map_injective (f := (modelCoords R s).val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← range_comp, Algebra.map_top, Subalgebra.range_val]
  unfold modelCoords
  exact congrArg (fun f => Algebra.adjoin R (range f)) (funext fun i => funext (glEntries_val i))

theorem surjective_subst : Function.Surjective (subst R s) := by
  rw [subst, ← AlgHom.range_eq_top, MvPolynomial.aeval_range, adjoin_glEntries]

theorem gl_mem : gl R s ∈ modelPoints R s (modelCoords R s) := by
  change GLRelations R s ≤ RingHom.ker (subst R s)
  rw [ker_subst]

variable {R s} [Algebra R A]

theorem hom_ext {f g : modelCoords R s →ₐ[R] A}
    (h : glmap f (gl R s) = glmap g (gl R s)) :
    f = g := by
  apply AlgHom.ext_of_adjoin_eq_top (adjoin_glEntries R s)
  rintro _ ⟨i, rfl⟩
  exact congrFun (by rw [← glEntries_map, ← glEntries_map, h] :
    f.toRingHom ∘ glEntries (gl R s) = g.toRingHom ∘ glEntries (gl R s)) i

end modelCoords

/-! ## Universal point -/

namespace modelPoints

open modelCoords

variable (s)

/-- Universal point. -/
def generic : modelPoints R s (modelCoords R s) :=
  ⟨_, gl_mem R s⟩

@[simp] theorem generic_val : (generic R s).val = gl R s := rfl

variable {R s}

@[simp] theorem post_point (x : s) :
    post (modelCoords.point R x) (generic R s) = of R x := rfl

variable [Algebra R A] [Algebra R B]

/-- Evaluation of coordinates. -/
def eval (x : modelPoints R s A) : modelCoords R s →ₐ[R] A :=
  (subst R s).liftOfSurjective (surjective_subst R s) (aeval (glEntries x.val))
    (le_trans (ker_subst R s).le x.prop)

@[simp] theorem eval_subst (x : modelPoints R s A) (p) :
    eval x (subst R s p) = aeval (glEntries x.val) p :=
  AlgHom.liftOfSurjective_apply ..

@[simp] theorem eval_glEntries (x : modelPoints R s A) (i) :
    eval x (glEntries (gl R s) i) = glEntries x.val i := by
  simpa [subst] using eval_subst x (.X i)

@[simp] theorem eval_gl (x : modelPoints R s A) :
    glmap (eval x) (gl R s) = x.val :=
  Units.ext (Matrix.ext fun i j => eval_glEntries x (false,i,j))

@[simp] theorem post_eval (x : modelPoints R s A) :
    post (eval x) (generic R s) = x :=
  Subtype.ext (eval_gl x)

@[simp] theorem eval_of (x : s) :
    eval (of R x) = modelCoords.point R x :=
  hom_ext (eval_gl (of R x))

theorem eval_post (f : A →ₐ[R] B) (x : modelPoints R s A) :
    eval (post f x) = f.comp (eval x) := by
  apply hom_ext
  change _ = glmap f (glmap (eval x) (gl R s))
  rw [eval_gl, eval_gl, post_val]

@[simp] theorem eval_post_generic (f : modelCoords R s →ₐ[R] A) :
    eval (post f (generic R s)) = f :=
  hom_ext (eval_gl (post f (generic R s)))

@[simp] theorem eval_generic : eval (generic R s) = .id R (modelCoords R s) :=
  eval_post_generic (.id ..)

variable (R s A) in
def equiv : modelPoints R s A ≃ (modelCoords R s →ₐ[R] A) where
  toFun := eval
  invFun f := post f (generic R s)
  left_inv := post_eval
  right_inv := eval_post_generic

@[simp] theorem equiv_apply (x : modelPoints R s A) : equiv R s A x = eval x := rfl

@[simp] theorem equiv_symm_apply (f : modelCoords R s →ₐ[R] A) :
    (equiv R s A).symm f = post f (generic R s) := rfl

/-- Cover a point by one over an algebra where it suffices to
test identities after specializing within the original set. -/
theorem exists_cover (x : modelPoints R s A) :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra R P) (p : modelPoints R s P)
      (f : P →ₐ[R] A) (g : s → P →ₐ[R] ℂ),
      post f p = x ∧ (∀ z, post (g z) p = of R z) ∧
      (∀ {u v}, (∀ z, g z u = g z v) → u = v) :=
  ⟨_, inferInstance, inferInstance, _, _, _, post_eval x, post_point, point_ext⟩

end modelPoints

/-! ## Testing on pairs -/

open scoped TensorProduct

theorem tensor_sum_linearIndependent {R M N : Type} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R]
    [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
    [Module.IsTorsionFree R M] (z : M ⊗[R] N) :
    ∃ (ι : Type) (I : Finset ι) (f : ι → M) (g : ι → N),
    LinearIndependent R f ∧ z = ∑ i ∈ I, f i ⊗ₜ[R] g i := by
  obtain ⟨W, hW, hz⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite
    _ (finite_singleton z)
  obtain ⟨y, rfl⟩ := hz (mem_singleton z)
  let b := Module.Free.chooseBasis R W
  obtain ⟨g, rfl⟩ := TensorProduct.eq_repr_basis_left b y
  refine ⟨_, g.support, _, g, b.linearIndependent.map' W.subtype (by simp), ?_⟩
  simp [Finsupp.sum]

variable {R} {m : Type} [DecidableEq m] [Fintype m] {t : Set (GL m ℂ)}
variable {K : Type} [Field K] [Algebra K ℂ]

section

variable [Algebra R K] [IsScalarTower R K ℂ]

theorem modelCoords_le : modelCoords R s ≤ (modelCoords K s).restrictScalars R :=
  Algebra.adjoin_le Algebra.subset_adjoin

variable [IsFractionRing R K]

theorem DefinedOver.modelCoords_linearIndependent (hs : DefinedOver K s)
    {ι : Type} {f : ι → modelCoords R s} (hf : LinearIndependent R f) :
    LinearIndependent ℂ (fun i => (f i).val) := by
  have hr (i) : RationalOn K (f i).val := by
    have h : (f i).val ∈ modelCoords K s := modelCoords_le (R := R) (K := K) (f i).prop
    rw [hs.modelCoords_eq_rcoords] at h
    exact h.2
  rw [hs.linearIndependent_iff hr, ← LinearIndependent.iff_fractionRing R K]
  exact hf.map' (modelCoords R s).val.toLinearMap
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)

variable [IsDomain R] [IsPrincipalIdealRing R]

open Algebra.TensorProduct

theorem DefinedOver.modelCoords_tensor_ext (hs : DefinedOver K s)
    {u v : modelCoords R s ⊗[R] modelCoords R t}
    (h : ∀ x y, Algebra.TensorProduct.lift (modelCoords.point R x) (modelCoords.point R y)
      (fun _ _ => Commute.all _ _) (u - v) = 0) :
    u = v := by
  have : Module.IsTorsionFree R ℂ := .trans K
  rw [← sub_eq_zero]
  generalize u - v = z at *
  obtain ⟨ι, I, f, g, hf, rfl⟩ := tensor_sum_linearIndependent z
  apply Finset.sum_eq_zero
  intro i hi
  have hg : g i = 0 := by
    apply modelCoords.point_ext
    intro y
    rw [map_zero]
    refine linearIndependent_iff'.mp (hs.modelCoords_linearIndependent hf)
      I (fun j => modelCoords.point R y (g j)) ?_ i hi
    ext x
    simpa [Finset.sum_apply, mul_comm] using h x y
  rw [hg, TensorProduct.tmul_zero]

open modelPoints

/-- Two-point version of `modelPoints.exists_cover`: we need one set defined
over the fraction field to keep the variables independent. -/
theorem DefinedOver.exists_pair_cover (hs : DefinedOver K s)
    [Algebra R A] (x : modelPoints R s A) (y : modelPoints R t A) :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra R P)
      (p : modelPoints R s P) (q : modelPoints R t P)
      (f : P →ₐ[R] A) (g : s × t → P →ₐ[R] ℂ),
      post f p = x ∧ post f q = y ∧
      (∀ z, post (g z) p = modelPoints.of R z.1) ∧ (∀ z, post (g z) q = modelPoints.of R z.2) ∧
      (∀ {u v}, (∀ z, g z u = g z v) → u = v) := by
  refine ⟨modelCoords R s ⊗[R] modelCoords R t, inferInstance, inferInstance,
    post includeLeft (generic R s), post includeRight (generic R t),
    Algebra.TensorProduct.lift (eval x) (eval y) (fun _ _ => .all _ _),
    fun z => Algebra.TensorProduct.lift (modelCoords.point R z.1)
      (modelCoords.point R z.2) (fun _ _ => .all _ _), ?_, ?_, ?_, ?_, ?_⟩
  · rw [post_post, lift_comp_includeLeft, post_eval]
  · rw [post_post, lift_comp_includeRight', post_eval]
  · intro z; rw [post_post, lift_comp_includeLeft, post_point]
  · intro z; rw [post_post, lift_comp_includeRight', post_point]
  · exact fun h => hs.modelCoords_tensor_ext (fun a b => by rw [map_sub, sub_eq_zero]; exact h (a,b))

end

instance modelCoords_reduced : IsReduced (modelCoords R s) where
  eq_zero f hf := modelCoords.point_ext fun x => by
    rw [map_zero]
    exact (hf.map (modelCoords.point R x)).eq_zero

theorem modelCoords_flat [IsDomain R] [IsPrincipalIdealRing R] [Module.IsTorsionFree R ℂ] :
    Module.Flat R (modelCoords R s) :=
  inferInstance

theorem modelCoords_flat_int : Module.Flat ℤ (modelCoords ℤ s) := modelCoords_flat

/-! ## Group Law -/

open modelPoints

section

variable [Algebra R A] {t u : Set (GL n ℂ)}

theorem modelPoints_one (hR : Function.Injective (algebraMap R ℂ)) (h : 1 ∈ s) :
    1 ∈ modelPoints R s A := by
  have h₁ : (1 : GL n R) ∈ modelPoints R s R := by
    rw [← modelPoints.map_mem_iff (f := Algebra.ofId R ℂ) hR, map_one]
    exact subset_modelPoints R h
  simpa using modelPoints.map_mem (Algebra.ofId R A) h₁

theorem modelPoints_inv (h : MapsTo Inv.inv s t) :
    MapsTo Inv.inv (modelPoints R s A) (modelPoints R t A) := by
  rintro x hx
  obtain ⟨P, _, _, p, f, g, hx', hp, he⟩ := exists_cover (⟨x,hx⟩ : modelPoints R s A)
  have hx'' : glmap f p.val = x := congrArg Subtype.val hx'
  rw [← hx'', ← map_inv]
  apply modelPoints.map_mem
  refine modelPoints.mem_of_forall he (fun z => subset_modelPoints R ?_)
  rw [map_inv, ← post_val, hp]
  exact h z.prop

variable [Algebra R K] [IsScalarTower R K ℂ] [IsFractionRing R K]
variable [IsDomain R] [IsPrincipalIdealRing R]

theorem DefinedOver.modelPoints_mul (hs : DefinedOver K s)
    (h : ∀ ⦃x⦄, x ∈ s → ∀ ⦃y⦄, y ∈ t → x * y ∈ u) :
    ∀ ⦃x⦄, x ∈ modelPoints R s A →
      ∀ ⦃y⦄, y ∈ modelPoints R t A → x * y ∈ modelPoints R u A := by
  intro x hx y hy
  obtain ⟨P, _, _, p, q, f, g, hx', hy', hp, hq, he⟩ :=
    hs.exists_pair_cover (⟨x,hx⟩ : modelPoints R s A) (⟨y,hy⟩ : modelPoints R t A)
  have hx'' : glmap f p.val = x := congrArg Subtype.val hx'
  have hy'' : glmap f q.val = y := congrArg Subtype.val hy'
  rw [← hx'', ← hy'', ← map_mul]
  apply modelPoints.map_mem
  refine modelPoints.mem_of_forall he (fun z => subset_modelPoints R ?_)
  rw [map_mul, ← post_val, ← post_val _ q, hp, hq]
  exact h z.1.prop z.2.prop

variable (R)

def DefinedOver.baseModelSubgroup {G : Subgroup (GL n ℂ)}
    (hG : DefinedOver K (G : Set (GL n ℂ))) (A : Type*) [CommRing A] [Algebra R A] :
    Subgroup (GL n A) where
  carrier := modelPoints R G A
  one_mem' := modelPoints_one (by
    rw [IsScalarTower.algebraMap_eq R K ℂ]
    exact (algebraMap K ℂ).injective.comp (IsFractionRing.injective R K)) G.one_mem
  inv_mem' hx := modelPoints_inv (fun _ => G.inv_mem) hx
  mul_mem' hx hy := hG.modelPoints_mul (fun _ hx _ hy => G.mul_mem hx hy) hx hy

end

variable {G : Subgroup (GL n ℂ)}

def DefinedOver.modelSubgroup (hG : DefinedOver K (G : Set (GL n ℂ)))
    (A : Type*) [CommRing A] [Algebra K A] : Subgroup (GL n A) :=
  hG.baseModelSubgroup K A

def DefinedOver.intModelSubgroup (hG : DefinedOver ℚ (G : Set (GL n ℂ)))
    (A : Type*) [CommRing A] : Subgroup (GL n A) :=
  hG.baseModelSubgroup ℤ A

theorem DefinedOver.modelSubgroup_coe [Algebra K A]
    (hG : DefinedOver K (G : Set (GL n ℂ))) :
    (hG.modelSubgroup A : Set (GL n A)) = modelPoints K G A := rfl

theorem DefinedOver.intModelSubgroup_coe (hG : DefinedOver ℚ (G : Set (GL n ℂ))) :
    (hG.intModelSubgroup A : Set (GL n A)) = modelPoints ℤ G A := rfl

theorem DefinedOver.intModelSubgroup_eq [Algebra ℚ A]
    (hG : DefinedOver ℚ (G : Set (GL n ℂ))) :
    hG.intModelSubgroup A = hG.modelSubgroup A :=
  SetLike.coe_injective modelPoints_int

theorem DefinedOver.modelSubgroup_complex (hG : DefinedOver K (G : Set (GL n ℂ)))
    (hc : ZClosed (G : Set (GL n ℂ))) :
    hG.modelSubgroup ℂ = G :=
  SetLike.coe_injective (hc.modelPoints_complex hG)

/-! ## Via rational coordinates -/

variable [Algebra K A] [Algebra K B]

namespace DefinedOver

variable (hs : DefinedOver K s)

def modelCoordsEquiv (hs : DefinedOver K s) : modelCoords K s ≃ₐ[K] rcoords K s :=
  Subalgebra.equivOfEq _ _ hs.modelCoords_eq_rcoords

@[simp] theorem modelCoordsEquiv_val (f : modelCoords K s) :
    (hs.modelCoordsEquiv f).val = f.val := rfl

@[simp] theorem modelCoordsEquiv_symm_val (f : rcoords K s) :
    (hs.modelCoordsEquiv.symm f).val = f.val := rfl

def modelPointsEquiv (hs : DefinedOver K s) :
    modelPoints K s A ≃ (rcoords K s →ₐ[K] A) :=
  (modelPoints.equiv K s A).trans (hs.modelCoordsEquiv.arrowCongr .refl)

theorem modelPointsEquiv_apply (x : modelPoints K s A) (f : rcoords K s) :
    hs.modelPointsEquiv x f = modelPoints.eval x (hs.modelCoordsEquiv.symm f) := rfl

theorem modelPointsEquiv_post (φ : A →ₐ[K] B) (x : modelPoints K s A) :
    hs.modelPointsEquiv (post φ x) = φ.comp (hs.modelPointsEquiv x) :=
  AlgHom.ext (fun f => by rw [modelPointsEquiv_apply, eval_post]; rfl)

@[simp] theorem modelPointsEquiv_of (x : s) :
    hs.modelPointsEquiv (modelPoints.of K x) = rpoint K x :=
  AlgHom.ext (fun f => by rw [modelPointsEquiv_apply, eval_of]; rfl)

end DefinedOver

section

variable {X : Type} [Preaffine X] [HasSigma X] {u : Set X}
variable {f : u → GL m ℂ} (hf : Regular f) (hr : RationalOn K f)

include hf hr in
theorem Regular.glEntries_mem_rcoords (i) :
    (fun x => glEntries (f x) i) ∈ rcoords K u :=
  ((regular_glEntries.comp hf).apply i).mem_rcoords
    ((rationalOn_pi_iff.mp (equivariantOver_glEntries.comp_rationalOn hr)) i)

def Regular.rcoordGL (hf : Regular f) (hr : RationalOn K f) : GL m (rcoords K u) :=
  glOfEntries (rcoords K u) f (hf.glEntries_mem_rcoords hr)

@[simp] theorem Regular.rpoint_rcoordGL (x : u) :
    glmap (rpoint K x) (hf.rcoordGL hr) = f x := rfl

theorem Regular.glEntries_rcoordGL (i) :
    glEntries (hf.rcoordGL hr) i = ⟨_, hf.glEntries_mem_rcoords hr i⟩ :=
  glEntries_glOfEntries ..

@[simp] theorem Regular.glEntries_rcoordGL_val (i) (x : u) :
    (glEntries (hf.rcoordGL hr) i).val x = glEntries (f x) i := by
  rw [Regular.glEntries_rcoordGL]

end

omit [Algebra K ℂ] in
theorem GL_ext_of_map {ι : Type*} {g : ι → A →ₐ[K] B}
    (hg : ∀ {u v}, (∀ i, g i u = g i v) → u = v)
    {x y : GL m A} (h : ∀ i, glmap (g i) x = glmap (g i) y) :
    x = y :=
  Units.ext (Matrix.ext fun i j => hg (fun z => congrArg (fun t : GL m B => t.val i j) (h z)))

/-! ## Evaluating regular maps -/

namespace Regular

section

variable {f : s → GL m ℂ} (hf : Regular f) (hr : RationalOn K f) (hs : DefinedOver K s)

/-- Evaluate a rational regular map at a point of the model. -/
def evalModel (hf : Regular f) (hr : RationalOn K f) (hs : DefinedOver K s)
    (x : modelPoints K s A) : GL m A :=
  glmap (hs.modelPointsEquiv x) (hf.rcoordGL hr)

theorem evalModel_post (φ : A →ₐ[K] B) (x : modelPoints K s A) :
    hf.evalModel hr hs (post φ x) = glmap φ (hf.evalModel hr hs x) := by
  unfold evalModel
  rw [hs.modelPointsEquiv_post]
  rfl

@[simp] theorem evalModel_of (x : s) :
    hf.evalModel hr hs (modelPoints.of K x) = f x := by
  rw [evalModel, hs.modelPointsEquiv_of, rpoint_rcoordGL]

theorem evalModel_mem (ht : ∀ x, f x ∈ t) (x : modelPoints K s A) :
    hf.evalModel hr hs x ∈ modelPoints K t A := by
  obtain ⟨P, _, _, p, a, g, rfl, hp, he⟩ := exists_cover x
  rw [evalModel_post]
  apply modelPoints.map_mem
  refine modelPoints.mem_of_forall he (fun z => subset_modelPoints K ?_)
  rw [← evalModel_post, hp, evalModel_of]
  exact ht z

def mapModel (hf : Regular f) (hr : RationalOn K f) (hs : DefinedOver K s)
    (ht : ∀ x, f x ∈ t) (x : modelPoints K s A) :
    modelPoints K t A :=
  ⟨_, hf.evalModel_mem hr hs ht x⟩

@[simp] theorem mapModel_val (ht : ∀ x, f x ∈ t) (x : modelPoints K s A) :
    (hf.mapModel hr hs ht x).val = hf.evalModel hr hs x := rfl

theorem mapModel_post (ht : ∀ x, f x ∈ t) (φ : A →ₐ[K] B) (x : modelPoints K s A) :
    hf.mapModel hr hs ht (post φ x) = post φ (hf.mapModel hr hs ht x) :=
  Subtype.ext (hf.evalModel_post hr hs φ x)

@[simp] theorem mapModel_of (ht : ∀ x, f x ∈ t) (x : s) :
    hf.mapModel hr hs ht (modelPoints.of K x) = modelPoints.of K ⟨_, ht x⟩ :=
  Subtype.ext (hf.evalModel_of hr hs x)

theorem evalModel_comp (ht : ∀ x, f x ∈ t) (ht' : DefinedOver K t)
    {n' : Type} [DecidableEq n'] [Fintype n']
    {g : t → GL n' ℂ} {j : s → GL n' ℂ}
    (hg : Regular g) (hgr : RationalOn K g)
    (hj : Regular j) (hjr : RationalOn K j)
    (hc : ∀ x, g ⟨_, ht x⟩ = j x)
    (x : modelPoints K s A) :
    hg.evalModel hgr ht' (hf.mapModel hr hs ht x) = hj.evalModel hjr hs x := by
  obtain ⟨P, _, _, p, a, b, rfl, hp, he⟩ := exists_cover x
  rw [mapModel_post, evalModel_post, evalModel_post]
  apply congrArg
  refine GL_ext_of_map he (fun z => ?_)
  rw [← evalModel_post, ← evalModel_post, ← mapModel_post, hp, mapModel_of,
    evalModel_of, evalModel_of]
  exact hc z

end

@[simp] theorem evalModel_val (hf : Regular (Subtype.val : s → GL n ℂ))
    (hr : RationalOn K (Subtype.val : s → GL n ℂ)) (hs : DefinedOver K s)
    (x : modelPoints K s A) :
    hf.evalModel hr hs x = x.val := by
  obtain ⟨P, _, _, p, a, g, rfl, hp, he⟩ := exists_cover x
  rw [post_val, evalModel_post]
  apply congrArg
  refine GL_ext_of_map he (fun z => ?_)
  rw [← evalModel_post, ← post_val, hp, evalModel_of, modelPoints.of_val]

end Regular

theorem DefinedOver.modelPointsEquiv_symm_val (hs : DefinedOver K s)
    (φ : rcoords K s →ₐ[K] A) :
    (hs.modelPointsEquiv.symm φ).val =
      glmap φ (regular_subtype_val.rcoordGL (rationalOn_val (K := K) (s := s))) := by
  rw [← regular_subtype_val.evalModel_val rationalOn_val hs, Regular.evalModel,
    Equiv.apply_symm_apply]

/-! ## Evaluating representations -/

namespace DefinedOver

def modelPost (hG : DefinedOver K (G : Set (GL n ℂ))) (φ : A →ₐ[K] B) :
    hG.modelSubgroup A →* hG.modelSubgroup B where
  toFun := modelPoints.post φ
  map_one' := Subtype.ext (map_one (glmap φ))
  map_mul' x y := Subtype.ext (map_mul (glmap φ) x.val y.val)

def modelOf (hG : DefinedOver K (G : Set (GL n ℂ))) :
    G →* hG.modelSubgroup ℂ :=
  Subgroup.inclusion (subset_modelPoints K)

variable (hG : DefinedOver K (G : Set (GL n ℂ)))

@[simp] theorem modelPost_val (φ : A →ₐ[K] B) (x : hG.modelSubgroup A) :
    (hG.modelPost φ x).val = glmap φ x.val := rfl

@[simp] theorem modelOf_val (x : G) :
    (hG.modelOf x).val = x := rfl

theorem exists_group_pair_cover (x y : hG.modelSubgroup A) :
    ∃ (P : Type) (_ : CommRing P) (_ : Algebra K P)
      (p q : hG.modelSubgroup P)
      (f : P →ₐ[K] A) (g : G × G → P →ₐ[K] ℂ),
      hG.modelPost f p = x ∧ hG.modelPost f q = y ∧
      (∀ z, hG.modelPost (g z) p = hG.modelOf z.1) ∧
      (∀ z, hG.modelPost (g z) q = hG.modelOf z.2) ∧
      (∀ {u v}, (∀ z, g z u = g z v) → u = v) :=
  hG.exists_pair_cover (R := K) (t := (G : Set (GL n ℂ))) x y

end DefinedOver

namespace Regular

variable {f : G →* GL m ℂ}
variable (hf : Regular f) (hr : RationalOn K f)
variable (hG : DefinedOver K (G : Set (GL n ℂ)))

theorem evalModel_modelPost (φ : A →ₐ[K] B) (x : hG.modelSubgroup A) :
    hf.evalModel hr hG (hG.modelPost φ x) = glmap φ (hf.evalModel hr hG x) :=
  hf.evalModel_post hr hG φ x

@[simp] theorem evalModel_modelOf (x : G) :
    hf.evalModel hr hG (hG.modelOf x) = f x :=
  hf.evalModel_of hr hG x

theorem evalModel_mul (x y : hG.modelSubgroup A) :
    hf.evalModel hr hG (x * y : hG.modelSubgroup A) =
      hf.evalModel hr hG x * hf.evalModel hr hG y := by
  obtain ⟨P, _, _, p, q, a, g, rfl, rfl, hp, hq, he⟩ :=
    hG.exists_group_pair_cover x y
  rw [← map_mul, evalModel_modelPost, evalModel_modelPost, evalModel_modelPost, ← map_mul]
  apply congrArg
  refine GL_ext_of_map he (fun z => ?_)
  rw [map_mul, ← evalModel_modelPost, ← evalModel_modelPost, ← evalModel_modelPost, map_mul,
    hp, hq, ← map_mul, evalModel_modelOf, evalModel_modelOf, evalModel_modelOf, map_mul]

def evalModelHom (hf : Regular f) (hr : RationalOn K f)
    (hG : DefinedOver K (G : Set (GL n ℂ))) (A : Type*) [CommRing A] [Algebra K A] :
    hG.modelSubgroup A →* GL m A :=
  MonoidHom.mk' _ (hf.evalModel_mul hr hG)

theorem evalModelHom_apply (x : hG.modelSubgroup A) :
    hf.evalModelHom hr hG A x = hf.evalModel hr hG x := rfl

def mapModelSubgroup {H : Subgroup (GL m ℂ)}
    (hf : Regular f) (hr : RationalOn K f)
    (hG : DefinedOver K (G : Set (GL n ℂ)))
    (hH : DefinedOver K (H : Set (GL m ℂ))) (ht : ∀ x, f x ∈ H)
    (A : Type*) [CommRing A] [Algebra K A] :
    hG.modelSubgroup A →* hH.modelSubgroup A :=
  (hf.evalModelHom hr hG A).codRestrict _ (fun x => hf.evalModel_mem hr hG ht x)

@[simp] theorem mapModelSubgroup_val {H : Subgroup (GL m ℂ)}
    (hH : DefinedOver K (H : Set (GL m ℂ))) (ht : ∀ x, f x ∈ H)
    (x : hG.modelSubgroup A) :
    (hf.mapModelSubgroup hr hG hH ht A x).val = hf.evalModel hr hG x := rfl

end Regular
end OAI.NumberTheory.Transcendence.Groups
