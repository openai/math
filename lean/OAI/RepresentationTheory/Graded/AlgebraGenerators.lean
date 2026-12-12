import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import OAI.Algebra.BigradedComplex.DGAlgebra
import OAI.RepresentationTheory.Graded.Cohomology

/-!
Bigraded algebras with homogeneous generators and the extension of graded derivations.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.BigradedDG

structure AlgebraGrading (A : Type) [Ring A] [_root_.Algebra ℂ A] extends Grading ℂ A where
  unit : (1 : A) ∈ toGrading.component 0
  mul : ∀ ⦃i j x y⦄, x ∈ toGrading.component i → y ∈ toGrading.component j → x*y ∈ toGrading.component (i+j)

variable {A B C : Type}
  [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
  {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C} {i j : Degree}

/-- Forgetful grading. -/
def underlyingGrading (D : DGAlgebra ℂ A) : AlgebraGrading A := ⟨D.toGrading, D.one_mem, D.mul_mem⟩

@[simp] theorem underlyingGrading_levels (D : DGAlgebra ℂ A) :
    (underlyingGrading D).toGrading = D.toGrading := rfl

/-- Multiplicative action. -/
structure MultiplicativeAction {G : Type} [Group G] {O : CoordinateRing G} (ρ : RationalRep O A) :
    Prop where
  one (g : G) : ρ g 1 = 1
  mul (g : G) (x y : A) : ρ g (x * y) = ρ g x * ρ g y

def MultiplicativeAction.hom {G : Type} [Group G] {O : CoordinateRing G} {ρ : RationalRep O A}
    (h : MultiplicativeAction ρ) (g : G) : A →ₐ[ℂ] A :=
  .ofLinearMap (ρ g) (h.one g) (h.mul g)

namespace AlgebraGrading

def ofAct (ρ : RationalRep torusCoords A) (h : MultiplicativeAction ρ) : AlgebraGrading A where
  toGrading := install ρ
  unit := (mem_install ρ).mpr (by simp [h.one])
  mul := by
    change Graded₂ _ _ _ (LinearMap.mul ℂ A)
    exact graded₂_iff.mpr (by rw [scale_install]; exact h.mul)

def PreservesGrading (R : AlgebraGrading A) (S : AlgebraGrading B) (f : A →ₐ[ℂ] B) : Prop :=
  PreservesDegree R.toGrading S.toGrading f.toLinearMap

theorem maps_id (R : AlgebraGrading A) : R.PreservesGrading R (.id ..) := fun _ _ h => h

theorem PreservesGrading.comp {f : A →ₐ[ℂ] B} {g : B →ₐ[ℂ] C}
    (hg : S.PreservesGrading T g) (hf : R.PreservesGrading S f) : R.PreservesGrading T (g.comp f) :=
  fun _ _ h => hg (hf h)

theorem scale_mul (R : AlgebraGrading A) (z : GradingTorus) (x y : A) :
    scale R.toGrading z (x*y) = scale R.toGrading z x * scale R.toGrading z y :=
  (graded₂_iff (b := LinearMap.mul ℂ A)).mp
    (show Graded₂ R.toGrading R.toGrading R.toGrading _ from R.mul) z x y

theorem scale_unit (R : AlgebraGrading A) (z : GradingTorus) : scale R.toGrading z 1 = 1 := by
  rw [scale_on R.unit, character_zero, one_smul]

theorem acts_scale (R : AlgebraGrading A) : MultiplicativeAction (scale R.toGrading) :=
  ⟨R.scale_unit, R.scale_mul⟩

theorem PreservesGrading.scale {f : A →ₐ[ℂ] B} (h : R.PreservesGrading S f) (z : GradingTorus)
    (x : A) :
    f (scale R.toGrading z x) = scale S.toGrading z (f x) :=
  PreservesDegree.scale h z x

def auto (R : AlgebraGrading A) (z : GradingTorus) : A →ₐ[ℂ] A := R.acts_scale.hom z

theorem maps_iff {f : A →ₐ[ℂ] B} :
    R.PreservesGrading S f ↔ ∀ z, f.comp (R.auto z) = (S.auto z).comp f :=
  ⟨fun h z => AlgHom.ext (h.scale z),
   fun h => graded_iff.mpr fun z x => DFunLike.congr_fun (h z) x⟩

theorem scalar (R : AlgebraGrading A) (c : ℂ) : algebraMap ℂ A c ∈ R.component 0 := by
  simpa [Algebra.smul_def] using (R.component 0).smul_mem c R.unit

def GradedCommute (R : AlgebraGrading A) (S : AlgebraGrading B) (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C) :
    Prop :=
  ∀ ⦃i j x y⦄, x ∈ R.component i → y ∈ S.component j →
    f x * g y = koszulSign i j • (g y * f x)

theorem GradedCommute.symm {f : A →ₐ[ℂ] C} {g : B →ₐ[ℂ] C}
    (h : R.GradedCommute S f g) : S.GradedCommute R g f := by
  intro j i y x hy hx
  rw [h hx hy, smul_smul, koszulSign_comm j i, koszulSign_sq, one_smul]

theorem cross_iff {f : A →ₐ[ℂ] C} {g : B →ₐ[ℂ] C} :
    R.GradedCommute S f g ↔ ∀ i, ∀ x ∈ R.component i, ∀ y,
      f x * g y = g (scale S.toGrading (signElement i) y) * f x := by
  constructor
  · intro h i x hx y
    induction y using S.toGrading.induction with
    | A => simp [*, add_mul, mul_add]
    | H j y hy => rw [scale_signElement hy, map_smul, smul_mul_assoc, h hx hy]
  · intro h i j x y hx hy
    rw [h i x hx, scale_signElement hy, map_smul, smul_mul_assoc]

theorem GradedCommute.mul_eq_sign_swap {f : A →ₐ[ℂ] C} {g : B →ₐ[ℂ] C}
    (h : R.GradedCommute S f g) {x : A} (hx : x ∈ R.component i) (y : B) :
    f x * g y = g (scale S.toGrading (signElement i) y) * f x :=
  cross_iff.mp h i x hx y

def Supercommutative (R : AlgebraGrading A) : Prop :=
  ∀ ⦃i j x y⦄, x ∈ R.component i → y ∈ R.component j → x*y = koszulSign i j • (y*x)

theorem Supercommutative.mul_eq_sign_swap (h : R.Supercommutative) {x : A} (hx : x ∈ R.component i)
    (y : A) :
    x*y = scale R.toGrading (signElement i) y * x :=
  (show R.GradedCommute R (.id ..) (.id ..) from h).mul_eq_sign_swap hx y

theorem Supercommutative.cross (h : T.Supercommutative) {f : A →ₐ[ℂ] C} {g : B →ₐ[ℂ] C}
    (hf : R.PreservesGrading T f) (hg : S.PreservesGrading T g) : R.GradedCommute S f g :=
  fun _ _ _ _ hx hy => h (hf hx) (hg hy)

/-- `Supercommutative` derivation of degree k. -/
structure IsGradedDerivation (R : AlgebraGrading A) (k : Degree) (d : A →ₗ[ℂ] A) : Prop where
  shift : Shift R.toGrading R.toGrading k d
  mul (x y : A) : d (x*y) = d x * y + scale R.toGrading (signElement k) x * d y

namespace IsGradedDerivation

variable {k : Degree} {d : A →ₗ[ℂ] A}

theorem unit (h : R.IsGradedDerivation k d) : d 1 = 0 := by
  have e := h.mul 1 1
  rwa [R.scale_unit, mul_one, one_mul, mul_one, left_eq_add] at e

theorem scalar (h : R.IsGradedDerivation k d) (c : ℂ) : d (algebraMap ℂ A c) = 0 := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, h.unit, smul_zero]

theorem through {s : Set A} (h : R.IsGradedDerivation k d)
    (hs : Algebra.adjoin ℂ s = ⊤)
    {e : B →ₗ[ℂ] B} (he : S.IsGradedDerivation k e)
    {f : A →ₐ[ℂ] B} (hf : R.PreservesGrading S f)
    (gen : ∀ x ∈ s, f (d x) = e (f x)) (x : A) :
    f (d x) = e (f x) := by
  have hx : x ∈ Algebra.adjoin ℂ s := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hx => exact gen _ hx
  | algebraMap c => rw [h.scalar, map_zero, f.commutes, he.scalar]
  | add => simp [*]
  | mul x y _ _ ih ih' =>
    rw [h.mul, map_add, map_mul, map_mul, map_mul, ih, ih', hf.scale, he.mul]

theorem scale_d (h : R.IsGradedDerivation k d) (z : GradingTorus) (x : A) :
    scale R.toGrading z (d x) = character z k • d (scale R.toGrading z x) :=
  shift_iff.mp h.shift z x

theorem square_zero {s : Set A} (h : R.IsGradedDerivation step d)
    (hs : Algebra.adjoin ℂ s = ⊤) (gen : ∀ x ∈ s, d (d x) = 0) (x : A) :
    d (d x) = 0 := by
  have hx : x ∈ Algebra.adjoin ℂ s := by rw [hs]; trivial
  induction hx using Algebra.adjoin_induction with
  | mem _ hx => exact gen _ hx
  | algebraMap c => rw [h.scalar, map_zero]
  | add => simp [*]
  | mul x y _ _ ih ih' =>
    rw [h.mul, map_add, h.mul, h.mul, h.scale_d (signElement step) x,
      ih, ih', signElement_step, character_minus, sign_step]
    simp

def dg (h : R.IsGradedDerivation step d) (hsq : ∀ x, d (d x) = 0) : DGAlgebra ℂ A where
  toGrading := R.toGrading
  d := d
  d_mem := h.shift
  d_sq := hsq
  one_mem := R.unit
  mul_mem := R.mul
  leibniz i x hx y := by
    rw [h.mul, scale_signElement hx, step_koszulSign, smul_mul_assoc]

theorem zero (R : AlgebraGrading A) (k : Degree) : R.IsGradedDerivation k 0 :=
  ⟨fun _ _ _ => Submodule.zero_mem _, by intros; simp⟩

end IsGradedDerivation

def zeroDifferential (R : AlgebraGrading A) : DGAlgebra ℂ A :=
  (IsGradedDerivation.zero R _).dg fun _ => rfl

end AlgebraGrading

variable {D : DGAlgebra ℂ A} {E : DGAlgebra ℂ B} {F : DGAlgebra ℂ C}

theorem pair_mul (D : DGAlgebra ℂ A) :
    IsChainPairing D.toComplex D.toComplex D.toComplex (LinearMap.mul ℂ A) where
  grade := D.mul_mem
  d x y := by
    induction x using D.toGrading.induction with
    | H i x hx =>
      rw [flipSign_on hx, map_smul (LinearMap.mul ℂ A)]
      exact D.leibniz hx y
    | A =>
      simp only [map_add, LinearMap.add_apply, *]
      abel

theorem derives_d (D : DGAlgebra ℂ A) : (underlyingGrading D).IsGradedDerivation step D.d :=
  ⟨D.d_mem, fun x y => by rw [signElement_step]; exact (pair_mul D).d x y⟩

theorem d_mul (D : DGAlgebra ℂ A) (x y : A) :
    D.d (x*y) = D.d x * y + flipSign D.toGrading x * D.d y := (pair_mul D).d x y

structure IsDGMap (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (f : A →ₐ[ℂ] B) : Prop where
  graded : (underlyingGrading D).PreservesGrading (underlyingGrading E) f
  d (x : A) : f (D.d x) = E.d (f x)

namespace IsDGMap
variable {f : A →ₐ[ℂ] B}

theorem id (D : DGAlgebra ℂ A) : IsDGMap D D (.id ..) :=
  ⟨AlgebraGrading.maps_id _, fun _ => rfl⟩

theorem comp {g : B →ₐ[ℂ] C} (hg : IsDGMap E F g) (hf : IsDGMap D E f) :
    IsDGMap D F (g.comp f) :=
  ⟨hg.graded.comp hf.graded, fun x => by simp [hf.d, hg.d]⟩

theorem chainCompatible (h : IsDGMap D E f) :
    ChainCompatible D.toComplex E.toComplex f.toLinearMap :=
  ⟨h.graded, h.d⟩

theorem of_chainCompatible (h : ChainCompatible D.toComplex E.toComplex f.toLinearMap) :
    IsDGMap D E f :=
  ⟨h.grade, h.d⟩

theorem of_gen (hf : (underlyingGrading D).PreservesGrading (underlyingGrading E) f) {s : Set A}
    (hs : Algebra.adjoin ℂ s = ⊤)
    (gen : ∀ x ∈ s, f (D.d x) = E.d (f x)) : IsDGMap D E f :=
  ⟨hf, (derives_d D).through hs (derives_d E) hf gen⟩

end IsDGMap

end

end OAI.RepresentationTheory.Graded

/-! Generating subspace of an algebra. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {i j : Degree} {L : Grading ℂ U} {M : Grading ℂ V} {N : Grading ℂ W}
variable {A B C : Type}
  [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
  {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C}
  {α : U →ₗ[ℂ] A}

def Generates (α : U →ₗ[ℂ] A) : Prop :=
  Algebra.adjoin ℂ (Set.range α) = ⊤

namespace Generates

variable (g : Generates α)
include g

@[elab_as_elim] theorem induction (a : A) {P : A → Prop}
    (scalar : ∀ z, P (algebraMap ℂ A z))
    (gen : ∀ x, P (α x))
    (add : ∀ a b, P a → P b → P (a+b))
    (mul : ∀ a b, P a → P b → P (a*b)) : P a := by
  have ha : a ∈ Algebra.adjoin ℂ (Set.range α) := by rw [g]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem a ha => obtain ⟨x,rfl⟩ := ha; exact gen x
  | algebraMap => exact scalar _
  | add _ _ _ _ h h' => exact add _ _ h h'
  | mul _ _ _ _ h h' => exact mul _ _ h h'

theorem ext {f f' : A →ₐ[ℂ] B} (h : ∀ x, f (α x) = f' (α x)) : f = f' :=
  AlgHom.ext fun a => by induction a using g.induction <;> simp [*]

/-- Word induction, last letter version. -/
@[elab_as_elim] theorem word (a : A) {P : A → Prop}
    (scalar : ∀ z, P (algebraMap ℂ A z))
    (add : ∀ a b, P a → P b → P (a+b))
    (next : ∀ a, P a → ∀ x, P (a * α x)) : P a := by
  suffices ∀ b, (∀ z : ℂ, P (z • b)) → ∀ z : ℂ, P (z • (b * a)) from
    by simpa using this 1 (fun z => by simpa [Algebra.smul_def] using scalar z) 1
  induction a using g.induction with
  | scalar c =>
    intro b h z
    rw [← Algebra.commutes, ← Algebra.smul_def, smul_smul]
    exact h _
  | gen x =>
    intro b h z
    rw [← smul_mul_assoc]
    exact next _ (h z) x
  | add a a' ih ih' =>
    intro b h z
    rw [mul_add, smul_add]
    exact add _ _ (ih b h z) (ih' b h z)
  | mul a a' ih ih' =>
    intro b h z
    rw [← mul_assoc]
    exact ih' _ (ih b h) z

omit g in
private theorem proj_mul (R : AlgebraGrading A) {b : A} (hb : b ∈ R.component i) (a : A)
    (j : Degree) :
    R.proj j (a*b) = R.proj (j-i) a * b := by
  induction a using R.toGrading.induction with
  | A => simp [*, add_mul]
  | H k a ha =>
    by_cases e : j = k+i
    · subst j; rw [add_sub_cancel_right, R.mem_component.mp ha, R.mem_component.mp (R.mul ha hb)]
    rw [R.proj_eq_zero_of_ne e (R.mul ha hb), R.proj_eq_zero_of_ne _ ha, zero_mul]
    exact fun h => e (sub_eq_iff_eq_add.mp h)

/-- Degree-preserving word induction. -/
@[elab_as_elim] theorem word_degree (h : PreservesDegree L R.toGrading α)
    (i : Degree) (a : A) (ha : a ∈ R.component i)
    {P : Degree → A → Prop}
    (scalar : ∀ z, P 0 (algebraMap ℂ A z))
    (zero : ∀ i, P i 0)
    (add : ∀ i a b, P i a → P i b → P i (a+b))
    (next : ∀ i, ∀ a ∈ R.component i, P i a → ∀ j, ∀ x ∈ L.component j, P (i+j) (a * α x)) :
      P i a := by
  rw [← R.mem_component.mp ha]
  clear ha
  induction a using g.word generalizing i with
  | scalar c =>
    by_cases e : i = 0
    · subst i; rw [R.mem_component.mp (R.scalar c)]; exact scalar c
    rw [R.proj_eq_zero_of_ne e (R.scalar c)]
    exact zero i
  | add a b ih ih' =>
    rw [map_add]
    exact add _ _ _ (ih i) (ih' i)
  | next a ih x =>
    induction x using L.induction with
    | A x y hx hy =>
      rw [map_add, mul_add, map_add]
      exact add _ _ _ hx hy
    | H j x hx =>
      rw [proj_mul _ (h hx)]
      simpa using next (i-j) _ (R.mem_component.mpr (R.proj_idempotent _ _)) (ih _) j x hx

theorem maps_iff (h : PreservesDegree L R.toGrading α) (f : A →ₐ[ℂ] B) :
    R.PreservesGrading S f ↔ PreservesDegree L S.toGrading (f.toLinearMap ∘ₗ α) := by
  refine ⟨fun hf => PreservesDegree.comp hf h, fun hf => ?_⟩
  rw [AlgebraGrading.maps_iff]
  intro z
  apply g.ext
  intro x
  change f (scale R.toGrading z (α x)) = scale S.toGrading z (f (α x))
  rw [← h.scale]
  exact hf.scale z x

open OAI.CategoryTheory.BigradedDG

/-- `Supercommutative` criterion on homogeneous letters. -/
theorem super (h : PreservesDegree L R.toGrading α)
    (hc : ∀ i j, ∀ x ∈ L.component i, ∀ y ∈ L.component j, α x * α y = koszulSign i j •
        (α y * α x)) :
    R.Supercommutative := by
  have letter (i) (x) (hx : x ∈ L.component i) (j) (a) (ha : a ∈ R.component j) :
      α x * a = koszulSign i j • (a * α x) := by
    refine g.word_degree h j a ha ?_ ?_ ?_ ?_
    · intro c; simp [Algebra.commutes, koszulSign]
    · simp
    · intro k a b ih ih'; rw [mul_add, add_mul, ih, ih', smul_add]
    · intro j a ha ih k y hy
      rw [← mul_assoc, ih, smul_mul_assoc, mul_assoc,
          hc _ _ x hx y hy, mul_smul_comm, smul_smul, koszulSign_add, mul_assoc]
  intro i j a b ha hb
  refine g.word_degree h i a ha ?_ ?_ ?_ ?_
  · intro c; simp [Algebra.commutes, koszulSign]
  · simp
  · intro k a c ih ih'; rw [add_mul, mul_add, ih, ih', smul_add]
  · intro i a ha ih k x hx
    rw [mul_assoc, letter k x hx j b hb, mul_smul_comm,
        ← mul_assoc, ih, smul_mul_assoc, smul_smul, add_koszulSign, mul_assoc, mul_comm]

theorem poly {G : Type} {O : CoordinateRing G} (f : G → A →ₐ[ℂ] B)
    (h : ∀ x, IsPolynomial O (fun q => f q (α x))) (a : A) :
    IsPolynomial O (fun q => f q a) := by
  induction a using g.induction with
  | scalar => simp only [AlgHom.commutes]; exact IsPolynomial.const _
  | gen x => exact h x
  | add _ _ ih ih' => simpa only [map_add] using ih.add ih'
  | mul _ _ ih ih' => simpa only [map_mul] using ih.mul ih'

variable {G : Type} [Group G] {O : CoordinateRing G}

/-- Construct action, compatible on generators. -/
def act (g : Generates α) (ρ : RationalRep O U) (f : G → A →ₐ[ℂ] A)
    (h : ∀ q x, f q (α x) = α (ρ q x)) : RationalRep O A where
  act q := (f q).toLinearMap
  one a := by
    have e : f 1 = .id ℂ A := g.ext (by simp [h])
    rw [e]; rfl
  mul q r a := by
    have e : f (q*r) = (f q).comp (f r) := g.ext (by simp [h, RationalRep.mul])
    rw [e]; rfl
  poly a := g.poly f (fun x => by simp_rw [h]; exact (ρ.poly x).map α) a

theorem deriv_shift (h : PreservesDegree L R.toGrading α)
    {u v : A →ₐ[ℂ] B}
    (hu : R.PreservesGrading S u) (hv : R.PreservesGrading S v)
    {d : A →ₗ[ℂ] B}
    (hd : ∀ a b, d (a*b) = d a * v b + u a * d b)
    {k : Degree} (hs : Shift L S.toGrading k (d ∘ₗ α)) :
    Shift R.toGrading S.toGrading k d := by
  intro i a ha
  refine g.word_degree h i a ha ?_ ?_ ?_ ?_
  · intro c
    have hd' : d 1 = 0 := by simpa using hd 1 1
    rw [Algebra.algebraMap_eq_smul_one, map_smul, hd', smul_zero]
    exact Submodule.zero_mem _
  · simp
  · intro i a b ih ih'; rw [map_add]; exact Submodule.add_mem _ ih ih'
  · intro i a ha ih j x hx
    rw [hd]
    apply Submodule.add_mem
    · rw [add_right_comm]
      exact S.mul ih (hv (h hx))
    · rw [add_assoc]
      exact S.mul (hu ha) (hs hx)

end Generates

end

end OAI.RepresentationTheory.Graded

/-! Tensor and exterior algebras. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {U V W : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  {i j : Degree} {L : Grading ℂ U} {M : Grading ℂ V} {N : Grading ℂ W}
variable {A B C : Type}
  [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
  {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C}
  {α : U →ₗ[ℂ] A}

/-- Free or exterior, according as p is false or true. -/
structure FreeFormAlgebra (p : Prop) (α : U →ₗ[ℂ] A) : Prop where
  gen : Generates α
  sq : p → ∀ x, α x * α x = 0
  lifts {B : Type} [Ring B] [_root_.Algebra ℂ B] (f : U →ₗ[ℂ] B)
    (h : p → ∀ x, f x * f x = 0) :
    ∃ g : A →ₐ[ℂ] B, ∀ x, g (α x) = f x

theorem tensorFreeFormAlgebra (U : Type) [AddCommGroup U] [Module ℂ U] :
    FreeFormAlgebra False (TensorAlgebra.ι ℂ : U →ₗ[ℂ] _) where
  gen := TensorAlgebra.adjoin_range_ι
  sq := False.elim
  lifts f _ := ⟨TensorAlgebra.lift ℂ f, by simp⟩

theorem exteriorFreeFormAlgebra (U : Type) [AddCommGroup U] [Module ℂ U] :
    FreeFormAlgebra True (ExteriorAlgebra.ι ℂ : U →ₗ[ℂ] _) where
  gen := CliffordAlgebra.adjoin_range_ι
  sq _ := ExteriorAlgebra.ι_sq_zero
  lifts f h :=
    ⟨ExteriorAlgebra.lift ℂ ⟨f, h trivial⟩, ExteriorAlgebra.lift_ι_apply ℂ f (h trivial)⟩

namespace FreeFormAlgebra
variable {p : Prop} (F : FreeFormAlgebra p α)
include F

def lift (F : FreeFormAlgebra p α) (f : U →ₗ[ℂ] B) (h : p → ∀ x, f x * f x = 0) :
    A →ₐ[ℂ] B :=
  (F.lifts f h).choose

@[simp] theorem lift_apply (f : U →ₗ[ℂ] B) (h) (x : U) :
    F.lift f h (α x) = f x :=
  (F.lifts f h).choose_spec x

def changeGen (F : FreeFormAlgebra p α) (f : U →ₗ[ℂ] U) : A →ₐ[ℂ] A :=
  F.lift (α ∘ₗ f) fun hp _ => F.sq hp _

@[simp] theorem changeGen_apply (f : U →ₗ[ℂ] U) (x : U) :
    F.changeGen f (α x) = α (f x) := F.lift_apply _ _ x

variable {G : Type} [Group G] {O : CoordinateRing G}

def act (F : FreeFormAlgebra p α) (ρ : RationalRep O U) : RationalRep O A :=
  F.gen.act ρ (fun g => F.changeGen (ρ g)) (fun _ => F.changeGen_apply _)

theorem acts (ρ : RationalRep O U) : MultiplicativeAction (F.act ρ) :=
  ⟨fun g => map_one (F.changeGen (ρ g)), fun _ => map_mul (F.changeGen _)⟩

theorem act_apply (ρ : RationalRep O U) (g : G) (x : U) :
    F.act ρ g (α x) = α (ρ g x) := F.changeGen_apply _ x

def gra (F : FreeFormAlgebra p α) (L : Grading ℂ U) : AlgebraGrading A :=
  AlgebraGrading.ofAct _ (F.acts (scale L))

theorem grade (L : Grading ℂ U) :
    PreservesDegree L (F.gra L).toGrading α := by
  rw [graded_iff]
  change (scale L).Intertwines (scale (install _)) _
  rw [scale_install]
  exact fun z x => (F.act_apply _ z x).symm

theorem deriv (u v : A →ₐ[ℂ] B) (δ : U →ₗ[ℂ] B)
    (h : p → ∀ x, δ x * v (α x) + u (α x) * δ x = 0) :
    ∃ d : A →ₗ[ℂ] B, (∀ x, d (α x) = δ x) ∧
      (∀ a b, d (a*b) = d a * v b + u a * d b) := by
  let f : U →ₗ[ℂ] Matrix (Fin 2) (Fin 2) B := {
    toFun x := !![u (α x), δ x; 0, v (α x)]
    map_add' := by
      intro x y; ext i j; fin_cases i <;> fin_cases j <;> simp
    map_smul' := by
      intro c x; ext i j; fin_cases i <;> fin_cases j <;> simp }
  have fe : p → ∀ x, f x * f x = 0 := by
    intro hp x
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [f, Matrix.mul_apply, Fin.sum_univ_two, ← map_mul, F.sq hp]
    rw [add_comm, h hp]
  obtain ⟨D, hD⟩ := F.lifts (B := Matrix (Fin 2) (Fin 2) B) f fe
  have diag (a) : D a 1 0 = 0 ∧ D a 0 0 = u a ∧ D a 1 1 = v a := by
    induction a using F.gen.induction with
    | scalar c =>
      simp [Algebra.algebraMap_eq_smul_one]
    | gen x => simp [hD, f]
    | add _ _ ih ih' => simp [ih,ih']
    | mul _ _ ih ih' =>
      simp [Matrix.mul_apply, Fin.sum_univ_two, ih, ih']
  refine ⟨Matrix.entryLinearMap ℂ _ 0 1 ∘ₗ D.toLinearMap, ?_, ?_⟩
  · intro x; change D (α x) 0 1 = _; rw [hD]; rfl
  · intro a b
    change D (a*b) 0 1 = D a 0 1 * v b + u a * D b 0 1
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two, (diag a).2.1,
        (diag b).2.2, add_comm]

end FreeFormAlgebra

open OAI.CategoryTheory.BigradedDG

/-- Odd degrees only. -/
def OnlyOdd (L : Grading ℂ U) : Prop :=
  SupportedIn L (fun i => signElement i = minus)

theorem OnlyOdd.comm (h : OnlyOdd L) {f : U →ₗ[ℂ] A}
    (hf : PreservesDegree L R.toGrading f) (hs : R.Supercommutative) (x : U) (y : A) :
    f x * y = flipSign R.toGrading y * f x := by
  refine SupportedIn.induction h x ?_ ?_ ?_
  · simp
  · intro _ _ ih ih'; rw [map_add, add_mul, ih, ih', mul_add]
  · intro i hi x hx
    rw [hs.mul_eq_sign_swap (hf hx), hi]

theorem OnlyOdd.eps (h : OnlyOdd L) {x : U} (hx : x ∈ L.component i) (hn : x ≠ 0) :
    sign ℂ i = -1 := by
  rw [← signElement_val, h hx hn]; simp [minus]

private theorem eps_of_signElement {i : Degree} (h : signElement i = minus) : sign ℂ i = -1 := by
  rw [← signElement_val, h]; simp [minus]

theorem OnlyOdd.scale (h : OnlyOdd L) {k : Degree} {f : U →ₗ[ℂ] A}
    (hf : PreservesDegree L R.toGrading f) (x : U) :
    scale R.toGrading (signElement k) (f x) = sign ℂ k • f x := by
  refine SupportedIn.induction h x ?_ ?_ ?_
  · simp
  · intro _ _ ih ih'; rw [map_add, map_add, ih, ih', smul_add]
  · intro i hi x hx
    rw [scale_signElement (hf hx), koszulSign_comm, ← character_signElement, hi, character_minus]

theorem OnlyOdd.flip (h : OnlyOdd L) {k : Degree} {f : U →ₗ[ℂ] V}
    (hf : Shift L M k f) (x : U) :
    flipSign M (f x) = - (sign ℂ k • f x) := by
  refine SupportedIn.induction h x ?_ ?_ ?_
  · simp
  · intro _ _ ih ih'; rw [map_add, map_add, ih, ih', smul_add, neg_add]
  · intro i hi x hx
    rw [flipSign_on (hf hx), sign_add, eps_of_signElement hi, neg_one_mul, neg_smul]

theorem OnlyOdd.sq (h : OnlyOdd L) {f : U →ₗ[ℂ] A}
    (hf : PreservesDegree L R.toGrading f) (hs : R.Supercommutative) (x : U) :
    f x * f x = 0 := by
  apply (smul_eq_zero_iff_right (by norm_num : (2 : ℂ) ≠ 0)).mp
  rw [two_smul, add_eq_zero_iff_eq_neg]
  have e := h.comm hf hs x (f x)
  have q := h.scale (k := step) hf x
  rw [signElement_step, sign_step, neg_one_smul] at q
  simpa only [flipSign, q, neg_mul] using e

namespace FreeFormAlgebra

variable {p : Prop} (F : FreeFormAlgebra p α)
include F

theorem super (hp : p) (h : OnlyOdd L) : (F.gra L).Supercommutative := by
  refine F.gen.super (F.grade L) ?_
  intro i j x hx y hy
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hy0 : y = 0
  · simp [hy0]
  rw [← character_signElement, h hx hx0, character_minus, h.eps hy hy0, neg_one_smul,
      ← add_eq_zero_iff_eq_neg]
  have e := F.sq hp (x+y)
  rwa [map_add, add_mul, mul_add, mul_add, F.sq hp, F.sq hp, zero_add, add_zero] at e

/-- Free extension of a degree-k derivation into a target. -/
theorem skew (h : p → OnlyOdd L) {v : A →ₐ[ℂ] B}
    (hv : (F.gra L).PreservesGrading S v) (hs : p → S.Supercommutative)
    {k : Degree} {δ : U →ₗ[ℂ] B} (hδ : Shift L S.toGrading k δ) :
    ∃ d : A →ₗ[ℂ] B, (∀ x, d (α x) = δ x) ∧
      Shift (F.gra L).toGrading S.toGrading k d ∧
      (∀ a b, d (a*b) = d a * v b + scale S.toGrading (signElement k) (v a) * d b) := by
  let u := (S.auto (signElement k)).comp v
  have hu : (F.gra L).PreservesGrading S u :=
    AlgebraGrading.PreservesGrading.comp (show S.PreservesGrading S _ from scale_graded _ _) hv
  have hf : PreservesDegree L S.toGrading (v.toLinearMap ∘ₗ α) :=
    PreservesDegree.comp hv (F.grade L)
  have rel : p → ∀ x, δ x * v (α x) + u (α x) * δ x = 0 := by
    intro hp x
    have he : u (α x) = sign ℂ k • v (α x) := (h hp).scale hf x
    have hc : v (α x) * δ x = flipSign S.toGrading (δ x) * v (α x) :=
      (h hp).comm hf (hs hp) x _
    rw [he, smul_mul_assoc, hc, (h hp).flip hδ, neg_mul, smul_neg, smul_mul_assoc,
        smul_smul, sign_sq, one_smul, add_neg_cancel]
  obtain ⟨d, e, hd⟩ := F.deriv u v δ rel
  have eqd : d ∘ₗ α = δ := LinearMap.ext e
  exact ⟨d, e, F.gen.deriv_shift (F.grade L) hu hv hd (eqd.symm ▸ hδ), hd⟩

end FreeFormAlgebra

end

end OAI.RepresentationTheory.Graded
