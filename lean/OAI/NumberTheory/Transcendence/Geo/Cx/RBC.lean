module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BackTower
public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChange
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.RingTheory.Flat.Basic

/-!
# A derived base change criterion

For `σ : R →+* S` and `f : X ⟶ₖ Y`, `f.RBC σ` means:

* `f` is σ-semilinear;
* resolving `S` by projectives `P` over `R`, the canonical map
  `Tot(P ⊗ X) → Y` is a quasi-isomorphism. (Sum total, `X` arbitrary.)

See `Cx.Hom.RBC` for precise universe / quantification convention.
This file sets up this concrete condition, which we'll be able to prove
and use via exact sequences and cohomological criteria, avoiding the
need for any formalism of derived categories or derived functors.

* `Cx.coeff R M X` tensors a complex with a module, M written first.
* `Cx.Res R N` is a projective resolution in explicit form, allowing
  for mixed universes.
-/

@[expose] public section
noncomputable section

universe u r s

open Function
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.Cx

variable {R : Type r} {S : Type s} [CommRing R] [CommRing S]
  {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]
  {X X' Y Y' : Cx} {i j k : ℤ}

/-- Tensor a complex with a module. -/
@[implicit_reducible] def coeff (R : Type*) [CommRing R]
    (M : Type*) [AddCommGroup M] [Module R M] (X : Cx) [X.Scalar R] : Cx where
  E i := .of (M ⊗[R] X.E i)
  d h := ((X.dLinear R h).lTensor M).toAddMonoidHom
  d_d {i j k} h g z := by
    change (X.dLinear R g).lTensor M ((X.dLinear R h).lTensor M z) = 0
    induction z using TensorProduct.inductionOn with
    | tmul => simp
    | add => simp [*]

namespace coeff

variable [X.Scalar R]

instance scalar : (coeff R M X).Scalar R where
  inst i := (inferInstance : Module R (M ⊗[R] X.E i))
  d_smul h := map_smul ((X.dLinear R h).lTensor M)

/-- Simple tensors. -/
def mk (R : Type*) [CommRing R] [Module R M] [X.Scalar R] :
    M →ₗ[R] X.E i →ₗ[R] (coeff R M X).E i :=
  TensorProduct.mk R M (X.E i)

@[elab_as_elim]
lemma induction {P : (coeff R M X).E i → Prop} (z)
    (zero : P 0) (mk : ∀ m x, P (mk R m x)) (add : ∀ x y, P x → P y → P (x+y)) : P z := by
  classical
  rcases eq_or_ne z 0 with rfl | _
  · exact zero
  · exact TensorProduct.inductionOn z mk add

@[simp] lemma d_mk (h : i+1=j) (m : M) (x : X.E i) :
    (coeff R M X).d h (mk R m x) = mk R m (X.d h x) :=
  LinearMap.lTensor_tmul M (X.dLinear R h) m x

@[simp] lemma reindex_mk (h : i=j) (m : M) (x : X.E i) :
    (coeff R M X).reindex h (mk R m x) = mk R m (X.reindex h x) := by subst j; rfl

lemma hom_ext {f g : coeff R M X ⟶ₖ Y}
    (h : ∀ i m x, f.f i (mk R m x) = g.f i (mk R m x)) : f = g := by
  refine Hom.ext fun i z => ?_
  induction z using coeff.induction with
  | zero => simp
  | mk => exact h ..
  | add => simp [*]

variable (R X) in
def incl (m : M) : X ⟶ₖ coeff R M X where
  f _ := (mk R m).toAddMonoidHom
  comm h x := d_mk h m x

@[simp] lemma incl_f_apply (m : M) (x : X.E i) :
    (incl R X m).f _ x = mk R m x := rfl

@[simp] lemma linear_incl (m : M) : (incl R X m).Linear R := fun _ => map_smul (mk R m)

@[simp] lemma cycle_mk (m : M) {x : X.E i} (hx : X.Cycle x) :
    (coeff R M X).Cycle (mk R m x) := hx.map (incl R X m)

/-- Change coefficient module. -/
def mapLeft (g : M →ₗ[R] N) (X : Cx) [X.Scalar R] : coeff R M X ⟶ₖ coeff R N X where
  f i := (g.rTensor (X.E i)).toAddMonoidHom
  comm h z := by
    change (X.dLinear R h).lTensor N (g.rTensor _ z) =
      g.rTensor _ ((X.dLinear R h).lTensor M z)
    induction z using TensorProduct.inductionOn with
    | tmul => simp
    | add => simp [*]

@[simp] lemma mapLeft_mk (g : M →ₗ[R] N) (m : M) (x : X.E i) :
    (mapLeft g X).f i (mk R m x) = mk R (g m) x :=
  LinearMap.rTensor_tmul _ g x m

@[simp] lemma linear_mapLeft (g : M →ₗ[R] N) : (mapLeft g X).Linear R :=
  fun _ => map_smul (g.rTensor _)

section
variable [X'.Scalar R] {f : X ⟶ₖ X'} (hf : f.Linear R)

variable (M) in
def mapRight (hf : f.Linear R) : coeff R M X ⟶ₖ coeff R M X' where
  f i := ((f.fLinear hf i).lTensor M).toAddMonoidHom
  comm h z := by
    change (X'.dLinear R h).lTensor M ((f.fLinear hf _).lTensor M z) =
      (f.fLinear hf _).lTensor M ((X.dLinear R h).lTensor M z)
    induction z using TensorProduct.inductionOn with
    | tmul => simp
    | add => simp [*]

@[simp] lemma mapRight_mk (m : M) (x : X.E i) :
    (mapRight M hf).f i (mk R m x) = mk R m (f.f i x) :=
  LinearMap.lTensor_tmul M (f.fLinear hf i) m x

@[simp] lemma linear_mapRight : (mapRight M hf).Linear R :=
  fun _ => map_smul ((f.fLinear hf _).lTensor M)

lemma exchange (g : M →ₗ[R] N) :
    (mapLeft g X').comp (mapRight M hf) = (mapRight N hf).comp (mapLeft g X) :=
  hom_ext (by simp)

end

end coeff

/-! ## Comparison modules -/

namespace Extend
variable [Algebra R S]
variable {B : Type*} [AddCommGroup B] [Module S B]
  (f : M →ₛₗ[algebraMap R S] B)

/-- Extend a semilinear map. -/
def moduleMap : S ⊗[R] M →ₗ[S] B := (IsBC.tensor R S M).lift f

@[simp] lemma moduleMap_tmul (s : S) (m : M) :
    moduleMap f (s ⊗ₜ[R] m) = s • f m := by
  have h : moduleMap f (1 ⊗ₜ[R] m) = f m := (IsBC.tensor R S M).lift_apply f m
  rw [← h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

lemma bijective_iff : Bijective (moduleMap f) ↔ IsBC (algebraMap R S) f :=
  ((IsBC.tensor R S M).iff_lift_bijective f).symm

end Extend

namespace Hom

variable [Algebra R S] [X.Scalar R] [Y.Scalar S]
  {f : X ⟶ₖ Y} (hf : f.Semilinear (algebraMap R S))

def extend (hf : f.Semilinear (algebraMap R S)) : coeff R S X ⟶ₖ Y where
  f i := (Extend.moduleMap (f.fSemilinear hf i)).toAddMonoidHom
  comm h z := by
    change Y.d h (Extend.moduleMap (f.fSemilinear hf _) z) =
      Extend.moduleMap (f.fSemilinear hf _) ((X.dLinear R h).lTensor S z)
    induction z using TensorProduct.inductionOn with
    | tmul => simp
    | add => simp [*]

@[simp] lemma extend_mk (s : S) (x : X.E i) :
    (extend hf).f _ (coeff.mk R s x) = s • f.f _ x :=
  Extend.moduleMap_tmul (f.fSemilinear hf i) s x

lemma extend_bijective_iff (i : ℤ) :
    Bijective ((extend hf).f i) ↔ IsBC (algebraMap R S) (f.f i) :=
  Extend.bijective_iff (f.fSemilinear hf i)

lemma semilinear_extend : (extend hf).Semilinear (algebraMap R S) := by
  intro i r z
  change S ⊗[R] X.E i at z
  change Extend.moduleMap (f.fSemilinear hf _) (r • (z : S ⊗[R] (X.E i))) = _
  rw [← IsScalarTower.algebraMap_smul S r, map_smul]
  rfl

end Hom

/-! ## Projective resolutions -/

structure Res (R : Type r) [CommRing R] (N : Type s) [AddCommGroup N] [Module R N] where
  F : ℕ → ModuleCat.{u} R
  projective (p) : Module.Projective R (F p)
  d (p) : F (p+1) →ₗ[R] F p
  π : F 0 →ₗ[R] N
  exact (p) : Exact (d (p+1)) (d p)
  exact_π : Exact (d 0) π
  surjective : Surjective π

attribute [instance] Res.projective

namespace Res

variable (P : Res R N)

@[simp] lemma d_d (p : ℕ) (x) : P.d p (P.d (p+1) x) = 0 := (P.exact p _).mpr ⟨x,rfl⟩

@[simp] lemma π_d (x) : P.π (P.d 0 x) = 0 := (P.exact_π _).mpr ⟨x,rfl⟩

section
variable (X) [X.Scalar R]

@[implicit_reducible] def tower : BackTower (fun p => coeff R (P.F p) X) where
  d p := coeff.mapLeft (P.d p) X
  d_d p := coeff.hom_ext (by simp)

@[simp] lemma tower_d (p : ℕ) : (P.tower X).d p = coeff.mapLeft (P.d p) X := rfl

instance : (P.tower X).IsLinear R := ⟨fun p => coeff.linear_mapLeft (P.d p)⟩

/-- Sum total representing tensor with the resolution. -/
abbrev total : Cx := (P.tower X).tot

lemma aug_zero : (coeff.mapLeft P.π X).comp ((P.tower X).d 0) = 0 :=
  coeff.hom_ext (by simp)

/-- Augment to the ordinary tensor. -/
def aug : P.total X ⟶ₖ coeff R N X :=
  (P.tower X).aug _ (P.aug_zero X)

@[simp] lemma aug_ι : (P.aug X).comp (P.tower X).ι = coeff.mapLeft P.π X :=
  BackTower.aug_ι ..

@[simp] lemma linear_aug : (P.aug X).Linear R :=
  BackTower.linear_aug _ _ (coeff.linear_mapLeft _)

end

section
variable [X.Scalar R] [X'.Scalar R] {f : X ⟶ₖ X'} (hf : f.Linear R)

def towerMap (hf : f.Linear R) : (P.tower X).Hom (P.tower X') where
  app p := coeff.mapRight (P.F p) hf
  comm p := coeff.exchange hf (P.d p)

@[simp] lemma towerMap_app (p : ℕ) :
    (P.towerMap hf).app p = coeff.mapRight (P.F p) hf := rfl

abbrev totalMap : P.total X ⟶ₖ P.total X' := (P.towerMap hf).tot

@[simp] lemma linear_totalMap : (P.totalMap hf).Linear R :=
  BackTower.Hom.Linear.tot (fun _ => coeff.linear_mapRight hf)

lemma aug_natural :
    (P.aug X').comp (P.totalMap hf) = (coeff.mapRight N hf).comp (P.aug X) :=
  (BackTower.map_aug _ _ _ _ _ _ (coeff.exchange hf P.π).symm).symm

end

section
variable [Algebra R S] (P : Res R S) [X.Scalar R] [Y.Scalar S]
  {f : X ⟶ₖ Y} (hf : f.Semilinear (algebraMap R S))

def compare : P.total X ⟶ₖ Y :=
  (Hom.extend hf).comp (P.aug X)

lemma semilinear_compare : (P.compare hf).Semilinear (algebraMap R S) :=
  (Hom.semilinear_extend hf).comp (P.linear_aug X).semi

lemma compare_square [X'.Scalar R] [Y'.Scalar S] {f' : X' ⟶ₖ Y'}
    (hf' : f'.Semilinear (algebraMap R S))
    {a : X ⟶ₖ X'} {b : Y ⟶ₖ Y'} (ha : a.Linear R) (hb : b.Linear S)
    (sq : b.comp f = f'.comp a) :
    b.comp (P.compare hf) = (P.compare hf').comp (P.totalMap ha) := by
  have h : b.comp (Hom.extend hf) = (Hom.extend hf').comp (coeff.mapRight S ha) := by
    apply coeff.hom_ext
    intro i s x
    simpa [hb.map_smul] using congrArg (s • ·) (Hom.congr_f sq x)
  rw [compare, compare, Hom.comp_assoc, aug_natural, ← Hom.comp_assoc, h, Hom.comp_assoc]

end
end Res

/-! ## Predicate -/

namespace Hom

variable [X.Scalar R] [Y.Scalar S]

/-- Derived base change criterion. We require the quasi-isomorphism
for every resolution (whose terms are in universe `max r s`, sufficient
to resolve by frees). As for `IsBC`, we also quantify over the unique
compatible algebra structure. -/
structure RBC (f : X ⟶ₖ Y) (σ : R →+* S) : Prop where
  semi : f.Semilinear σ
  test : ∀ [Algebra R S], algebraMap R S = σ →
    ∀ (hf : f.Semilinear (algebraMap R S)) (P : Res.{max r s} R S), (P.compare hf).Qiso

lemma RBC.semilinear {f : X ⟶ₖ Y} {σ : R →+* S} (h : f.RBC σ) : f.Semilinear σ := h.semi

variable [alg : Algebra R S] {f : X ⟶ₖ Y}

lemma RBC.qiso (h : f.RBC (algebraMap R S)) (P : Res.{max r s} R S) :
    (P.compare h.semi).Qiso := h.test rfl _ P

lemma RBC.of_qiso (hf : f.Semilinear (algebraMap R S))
    (h : ∀ P : Res.{max r s} R S, (P.compare hf).Qiso) :
    f.RBC (algebraMap R S) := by
  refine ⟨hf, ?_⟩
  intro alg' he
  have : alg' = alg := Algebra.algebra_ext _ _ (DFunLike.congr_fun he)
  subst alg'
  exact fun _ => h

lemma rbc_iff (hf : f.Semilinear (algebraMap R S)) :
    f.RBC (algebraMap R S) ↔ ∀ P : Res.{max r s} R S, (P.compare hf).Qiso :=
  ⟨fun h => h.qiso, RBC.of_qiso hf⟩

end Hom

namespace NatX
open CategoryTheory
variable {C : Type*} [Category* C] {F : C ⥤ Cx} {G : C ⥤ Cx} [ScalarF R F] [ScalarF S G]

def RBC (a : NatX F G) (σ : R →+* S) : Prop := ∀ i, (a.app i).RBC σ

lemma RBC.semi {a : NatX F G} {σ : R →+* S} (h : a.RBC σ) : a.Semilinear σ :=
  fun i => (h i).semi

end NatX

/-! ## Existence of resolutions -/

namespace Res
namespace Free

variable (R) (N : Type s) [AddCommGroup N] [Module R N]

/-- Successive syzygy object. -/
@[implicit_reducible] def K : ℕ → ModuleCat.{max r s} R :=
  Nat.rec (.of R (ULift.{r} N))
    (fun _ A => .of R (LinearMap.ker (Finsupp.linearCombination R (@id A))))

@[implicit_reducible] def F (p : ℕ) : ModuleCat.{max r s} R :=
  .of R (K R N p →₀ R)

instance free (p) : Module.Free R (F R N p) :=
  (inferInstance : Module.Free R (K R N p →₀ R))

def cover (p) : F R N p →ₗ[R] K R N p := Finsupp.linearCombination R id

lemma cover_surj (p) : Surjective (cover R N p) :=
  Finsupp.linearCombination_id_surjective R _

def emb (p) : K R N (p+1) →ₗ[R] F R N p :=
  (LinearMap.ker (cover R N p)).subtype

lemma emb_inj (p) : Injective (emb R N p) := Subtype.val_injective

def d (p) : F R N (p+1) →ₗ[R] F R N p := (emb R N p).comp (cover R N (p+1))

lemma exact_cover (p) : Exact (d R N p) (cover R N p) := by
  intro x
  constructor
  · intro hx
    obtain ⟨y,hy⟩ := cover_surj R N (p+1) ⟨x,hx⟩
    exact ⟨y, congrArg (emb R N p) hy⟩
  · rintro ⟨y,rfl⟩
    exact (cover R N (p+1) y).property

def base : K R N 0 ≃ₗ[R] N := ULift.moduleEquiv

lemma exists_free : ∃ P : Res.{max r s} R N, ∀ p, Module.Free R (P.F p) :=
  ⟨{ F := F R N
     projective := fun _ => inferInstance
     d := d R N
     π := (base R N).toLinearMap.comp (cover R N 0)
     exact := fun p x => by
       change emb R N p (cover R N (p+1) x) = 0 ↔ _
       rw [map_eq_zero_iff _ (emb_inj R N p)]
       exact exact_cover R N (p+1) x
     exact_π := fun x => by
       change base R N (cover R N 0 x) = 0 ↔ _
       rw [map_eq_zero_iff _ (base R N).injective]
       exact exact_cover R N 0 x
     surjective := (base R N).surjective.comp (cover_surj R N 0) }, free R N⟩

instance : Nonempty (Res.{max r s} R N) := ⟨(exists_free R N).choose⟩

end Free

/-! ## Independence of the resolution -/

variable {P Q O : Res R N}

structure Map (P Q : Res R N) where
  f (p) : P.F p →ₗ[R] Q.F p
  comm (p) (x) : Q.d p (f (p+1) x) = f p (P.d p x)
  comm_π (x) : Q.π (f 0 x) = P.π x

attribute [simp] Map.comm Map.comm_π

lemma lift_aux {A : Type*} [AddCommGroup A] [Module R A] [Module.Projective R A]
    (f : M →ₗ[R] N) (g : A →ₗ[R] N) (h : ∀ x, g x ∈ Set.range f) :
    ∃ s : A →ₗ[R] M, ∀ x, f (s x) = g x := by
  obtain ⟨s,hs⟩ := Module.projective_lifting_property f.rangeRestrict
    (g.codRestrict (LinearMap.range f) h) f.surjective_rangeRestrict
  exact ⟨s, fun x => congrArg Subtype.val (DFunLike.congr_fun hs x)⟩

lemma choose_chain {A : ℕ → Type*} (base : A 0 → Prop)
    (rel : ∀ n, A n → A (n+1) → Prop) (good : ∀ n, A n → Prop)
    (start : ∃ a, base a ∧ good 0 a)
    (step : ∀ n a, good n a → ∃ b, rel n a b ∧ good (n+1) b) :
    ∃ s : ∀ n, A n, base (s 0) ∧ ∀ n, rel n (s n) (s (n+1)) := by
  obtain ⟨a,ha,ga⟩ := start
  choose f hf gf using step
  let s : ∀ n, {x // good n x} :=
    Nat.rec ⟨a,ga⟩ (fun n y => ⟨f n y.val y.property, gf n y.val y.property⟩)
  exact ⟨fun n => (s n).val, ha, fun n => hf n _ _⟩

instance : Nonempty (Map P Q) := by
  refine (choose_chain (A := fun n => P.F n →ₗ[R] Q.F n)
    (fun f => ∀ x, Q.π (f x) = P.π x)
    (fun n f g => ∀ x, Q.d n (g x) = f (P.d n x))
    (fun n f => ∀ x, f (P.d n x) ∈ Set.range (Q.d n)) ?_ ?_
    ).elim (fun f h => ⟨⟨f,h.2,h.1⟩⟩)
  · obtain ⟨f,h⟩ := lift_aux Q.π P.π (fun _ => Q.surjective _)
    exact ⟨f,h, fun x => (Q.exact_π _).mp (by simp [h])⟩
  · intro n f hf
    obtain ⟨g,h⟩ := lift_aux (Q.d n) (f.comp (P.d n)) hf
    exact ⟨g,h, fun x => (Q.exact n _).mp (by simp [h])⟩

namespace Map

def id (P : Res R N) : Map P P where
  f _ := LinearMap.id
  comm _ _ := rfl
  comm_π _ := rfl

def comp (g : Map Q O) (f : Map P Q) : Map P O where
  f n := (g.f n).comp (f.f n)
  comm _ _ := by simp
  comm_π _ := by simp

lemma homotopy (f g : Map P Q) :
    ∃ s : ∀ n, P.F n →ₗ[R] Q.F (n+1),
      (∀ x, Q.d 0 (s 0 x) = f.f 0 x - g.f 0 x) ∧
      ∀ n x, Q.d (n+1) (s (n+1) x) = f.f (n+1) x - g.f (n+1) x - s n (P.d n x) := by
  apply choose_chain (A := fun n => P.F n →ₗ[R] Q.F (n+1))
    (fun s => ∀ x, Q.d 0 (s x) = f.f 0 x - g.f 0 x)
    (fun n s t => ∀ x, Q.d (n+1) (t x) = f.f (n+1) x - g.f (n+1) x - s (P.d n x))
    (fun n s => ∀ x, f.f (n+1) x - g.f (n+1) x - s (P.d n x) ∈ Set.range (Q.d (n+1)))
  · obtain ⟨s,h⟩ := lift_aux (Q.d 0) (f.f 0 - g.f 0)
      (fun x => (Q.exact_π _).mp (by simp))
    exact ⟨s,h, fun x => (Q.exact 0 _).mp (by simp [h])⟩
  · intro n s hs
    obtain ⟨t,h⟩ := lift_aux (Q.d (n+1)) (f.f (n+1) - g.f (n+1) - s.comp (P.d n)) hs
    exact ⟨t,h, fun x => (Q.exact (n+1) _).mp (by simp [h])⟩

variable (X) [X.Scalar R]

def tower (f : Map P Q) : (P.tower X).Hom (Q.tower X) where
  app p := coeff.mapLeft (f.f p) X
  comm p := coeff.hom_ext (by simp)

@[simp] lemma tower_app (f : Map P Q) (p : ℕ) :
    (f.tower X).app p = coeff.mapLeft (f.f p) X := rfl

@[simp] lemma tower_comp (g : Map Q O) (f : Map P Q) :
    (g.comp f).tower X = (g.tower X).comp (f.tower X) :=
  BackTower.Hom.ext fun _ => coeff.hom_ext (by simp [comp])

@[simp] lemma tower_id : (id P).tower X = BackTower.Hom.id _ :=
  BackTower.Hom.ext fun _ => coeff.hom_ext (by simp [id])

lemma tower_homotopy (f g : Map P Q) :
    Nonempty (BackTower.RowHomotopy (f.tower X) (g.tower X)) := by
  obtain ⟨s,h0,hs⟩ := homotopy f g
  exact ⟨⟨fun p => coeff.mapLeft (s p) X,
    coeff.hom_ext (by simp [h0]), fun p => coeff.hom_ext (by simp [hs])⟩⟩

def total (f : Map P Q) : P.total X ⟶ₖ Q.total X := (f.tower X).tot

@[simp] lemma total_comp (g : Map Q O) (f : Map P Q) :
    (g.comp f).total X = (g.total X).comp (f.total X) := by simp [total]

@[simp] lemma total_id : (id P).total X = Hom.id _ := by simp [total]

lemma total_homotopy (f g : Map P Q) :
    Nonempty (Homotopy (f.total X) (g.total X)) :=
  (tower_homotopy X f g).map BackTower.RowHomotopy.tot

lemma total_inverse (g : Map Q P) (f : Map P Q) (i : ℤ) :
    LeftInverse ((g.total X).H i) ((f.total X).H i) := by
  obtain ⟨h⟩ := total_homotopy X (g.comp f) (id _)
  intro x
  simpa using DFunLike.congr_fun (h.H_eq i) x

lemma qiso_total (f : Map P Q) : (f.total X).Qiso := fun i =>
  let g := Classical.ofNonempty (α := Map Q P)
  bijective_iff_has_inverse.mpr ⟨_, total_inverse X g f i, total_inverse X f g i⟩

lemma aug_total (f : Map P Q) : (Q.aug X).comp (f.total X) = P.aug X :=
  (BackTower.map_aug _ (P.aug_zero X) _ _ (f.tower X) (Hom.id _) (coeff.hom_ext (by simp))).symm

end Map

variable [Algebra R S] (P Q : Res R S) [X.Scalar R] [Y.Scalar S]
  {f : X ⟶ₖ Y} (hf : f.Semilinear (algebraMap R S))

lemma qiso_compare_iff : (P.compare hf).Qiso ↔ (Q.compare hf).Qiso := by
  obtain ⟨g⟩ := (inferInstance : Nonempty (Map P Q))
  rw [compare, compare, ← g.aug_total X, ← Hom.comp_assoc]
  exact ⟨(g.qiso_total X).cancel_right, fun h => h.comp (g.qiso_total X)⟩

end Res

namespace Hom
variable [Algebra R S] [X.Scalar R] [Y.Scalar S] {f : X ⟶ₖ Y}

/-- Testing using any one projective resolution, in any universe. -/
lemma rbc_iff_compare (P : Res R S) (hf : f.Semilinear (algebraMap R S)) :
    f.RBC (algebraMap R S) ↔ (P.compare hf).Qiso := by
  rw [rbc_iff hf]
  constructor
  · intro h
    obtain ⟨Q⟩ := (inferInstance : Nonempty (Res.{max r s} R S))
    exact (P.qiso_compare_iff Q hf).mpr (h Q)
  · exact fun h Q => (P.qiso_compare_iff Q hf).mp h

end Hom

end OAI.NumberTheory.Transcendence.Cx
