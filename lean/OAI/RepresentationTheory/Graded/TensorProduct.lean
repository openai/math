import OAI.RepresentationTheory.Graded.AlgebraGenerators

/-!
Tensor products of graded algebras and complexes with the Koszul sign rule.
-/

/-! The graded tensor product as a ℂ-algebra. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.BigradedDG

variable {A B C : Type}
  [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
  {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C} {i j : Degree}

def GradedTensor (_ : AlgebraGrading A) (_ : AlgebraGrading B) : Type := A ⊗[ℂ] B

namespace GradedTensor

instance : AddCommGroup (GradedTensor R S) := inferInstanceAs (AddCommGroup (A ⊗[ℂ] B))

instance : Module ℂ (GradedTensor R S) := inferInstanceAs (Module ℂ (A ⊗[ℂ] B))

def tmul (R : AlgebraGrading A) (S : AlgebraGrading B) : A →ₗ[ℂ] B →ₗ[ℂ] GradedTensor R S :=
  TensorProduct.mk ℂ A B

def lift {U : Type} [AddCommGroup U] [Module ℂ U] (R : AlgebraGrading A) (S : AlgebraGrading B)
    (b : A →ₗ[ℂ] B →ₗ[ℂ] U) : GradedTensor R S →ₗ[ℂ] U :=
  TensorProduct.lift b

@[simp] theorem lift_tmul {U : Type} [AddCommGroup U] [Module ℂ U]
    (b : A →ₗ[ℂ] B →ₗ[ℂ] U) (x : A) (y : B) :
    lift R S b (tmul R S x y) = b x y := rfl

@[elab_as_elim]
theorem induction (t : GradedTensor R S) {P : GradedTensor R S → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (tmul : ∀ a b, P (tmul R S a b)) : P t :=
  by have _ := zero; exact TensorProduct.inductionOn t tmul add

@[elab_as_elim]
theorem induction_right (t : GradedTensor R S) {P : GradedTensor R S → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (on : ∀ i a b, b ∈ S.component i → P (tmul R S a b)) : P t := by
  refine induction t zero add ?_
  intro a b
  induction b using S.toGrading.induction with
  | H i b hb => exact on i a b hb
  | A _ _ h h' => rw [map_add]; exact add _ _ h h'

private def raw (R : AlgebraGrading A) (S : AlgebraGrading B) (i : Degree) :
    B →ₗ[ℂ] A →ₗ[ℂ] GradedTensor R S →ₗ[ℂ] GradedTensor R S :=
  let f : A →ₗ[ℂ] A →ₗ[ℂ] A :=
    ((LinearMap.mul ℂ A).flip ∘ₗ scale R.toGrading (signElement i)).flip
  ((TensorProduct.mapBilinear (RingHom.id ℂ) A B A B).comp f).flip.comp (LinearMap.mul ℂ B)

private def μ (R : AlgebraGrading A) (S : AlgebraGrading B) :
    GradedTensor R S →ₗ[ℂ] GradedTensor R S →ₗ[ℂ] GradedTensor R S :=
  lift R S (S.toGrading.sumMaps (raw R S)).flip

private theorem μ_eval {b : B} (hb : b ∈ S.component i) (a a' : A) (b' : B) :
    μ R S (tmul R S a b) (tmul R S a' b') =
      tmul R S (a * scale R.toGrading (signElement i) a') (b * b') := by
  rw [μ, lift_tmul, LinearMap.flip_apply, S.toGrading.sumMaps_apply hb]
  rfl

private theorem assoc (x y z : GradedTensor R S) :
    μ R S (μ R S x y) z = μ R S x (μ R S y z) := by
  induction x using induction_right with
  | zero => simp
  | add => simp [*]
  | on i a b hb =>
    induction y using induction_right with
    | zero => simp
    | add => simp [*]
    | on j a' b' hb' =>
      induction z using induction with
      | zero => simp
      | add => simp [*]
      | tmul =>
        rw [μ_eval hb, μ_eval (S.mul hb hb'), μ_eval hb', μ_eval hb,
          R.scale_mul, signElement_add, RationalRep.mul, mul_assoc, mul_assoc]

instance : Ring (GradedTensor R S) where
  toAddCommGroup := inferInstance
  mul := fun x y => μ R S x y
  one := tmul R S 1 1
  mul_assoc := assoc
  one_mul x := by
    change μ R S (tmul R S 1 1) x = _
    induction x using induction with
    | zero => simp
    | add => simp [*]
    | tmul => rw [μ_eval S.unit, signElement_zero, RationalRep.one, one_mul, one_mul]
  mul_one x := by
    change μ R S x (tmul R S 1 1) = _
    induction x using induction_right with
    | zero => simp
    | add => simp [*]
    | on i a b hb => rw [μ_eval hb, R.scale_unit, mul_one, mul_one]
  left_distrib x y z := map_add (μ R S x) y z
  right_distrib x y z := map_add ((μ R S).flip z) x y
  mul_zero x := map_zero (μ R S x)
  zero_mul x := map_zero ((μ R S).flip x)

instance : Algebra ℂ (GradedTensor R S) :=
  Algebra.ofModule
    (fun r x y => map_smul ((μ R S).flip y) r x)
    (fun r x y => map_smul (μ R S x) r y)

theorem tmul_mul {b : B} (hb : b ∈ S.component i) (a a' : A) (b' : B) :
    tmul R S a b * tmul R S a' b' =
      tmul R S (a * scale R.toGrading (signElement i) a') (b * b') :=
  μ_eval hb _ _ _

theorem tmul_one (R : AlgebraGrading A) (S : AlgebraGrading B) : tmul R S 1 1 = 1 := rfl

theorem tmul_mul_left (a a' : A) (b' : B) :
    tmul R S a 1 * tmul R S a' b' = tmul R S (a*a') b' := by
  rw [tmul_mul S.unit, signElement_zero, RationalRep.one, one_mul]

theorem tmul_mul_right (a : A) (b b' : B) :
    tmul R S a b * tmul R S 1 b' = tmul R S a (b*b') := by
  induction b using S.toGrading.induction with
  | A => simp [*, add_mul]
  | H i b hb => rw [tmul_mul hb, R.scale_unit, mul_one]

def left (R : AlgebraGrading A) (S : AlgebraGrading B) : A →ₐ[ℂ] GradedTensor R S :=
  .ofLinearMap ((tmul R S).flip 1) rfl (fun _ _ => (tmul_mul_left ..).symm)

def right (R : AlgebraGrading A) (S : AlgebraGrading B) : B →ₐ[ℂ] GradedTensor R S :=
  .ofLinearMap (tmul R S 1) rfl (fun _ _ => (tmul_mul_right ..).symm)

theorem left_apply (a : A) : left R S a = tmul R S a 1 := rfl

theorem right_apply (b : B) : right R S b = tmul R S 1 b := rfl

theorem left_right (a : A) (b : B) : left R S a * right R S b = tmul R S a b := by
  rw [left_apply, right_apply, tmul_mul_left, mul_one]

theorem cross (R : AlgebraGrading A) (S : AlgebraGrading B) :
    R.GradedCommute S (left R S) (right R S) :=
  AlgebraGrading.GradedCommute.symm (AlgebraGrading.cross_iff.mpr fun i b hb a => by
    rw [left_right, left_apply, right_apply, tmul_mul hb, one_mul, mul_one])

theorem ext {f g : GradedTensor R S →ₐ[ℂ] C}
    (hl : ∀ a, f (left R S a) = g (left R S a))
    (hr : ∀ b, f (right R S b) = g (right R S b)) :
    f = g := by
  ext t
  induction t using induction with
  | zero => simp
  | add => simp [*]
  | tmul => rw [← left_right, map_mul, map_mul, hl, hr]

private def lev (R : AlgebraGrading A) (S : AlgebraGrading B) : Grading ℂ (GradedTensor R S) :=
  tensorL R.toGrading S.toGrading

private theorem scale_eval (R : AlgebraGrading A) (S : AlgebraGrading B) (z : GradingTorus) (a : A)
    (b : B) :
    scale (lev R S) z (tmul R S a b) =
      tmul R S (scale R.toGrading z a) (scale S.toGrading z b) :=
  scale_tmul ..

def gra (R : AlgebraGrading A) (S : AlgebraGrading B) : AlgebraGrading (GradedTensor R S) where
  toGrading := lev R S
  unit := by
    have h := degree_tmul R.unit S.unit
    exact h
  mul := by
    change Graded₂ _ _ _ (LinearMap.mul ℂ (GradedTensor R S))
    apply graded₂_iff.mpr
    intro z x y
    change scale (lev R S) z (x*y) = scale (lev R S) z x * scale (lev R S) z y
    induction x using induction_right with
    | zero => simp
    | add => simp [*, add_mul]
    | on i a b hb =>
      induction y using induction with
      | zero => simp
      | add => simp [*, mul_add]
      | tmul =>
        rw [tmul_mul hb, scale_eval, scale_eval, scale_eval,
          tmul_mul (scale_graded _ z hb), R.scale_mul, S.scale_mul, scale_comm]

theorem tmul_degree {a : A} {b : B} (ha : a ∈ R.component i) (hb : b ∈ S.component j) :
    tmul R S a b ∈ (gra R S).component (i+j) :=
  by
    have h := degree_tmul ha hb
    exact h

theorem scale_tmul' (R : AlgebraGrading A) (S : AlgebraGrading B) (z : GradingTorus) (a : A)
    (b : B) :
    scale (gra R S).toGrading z (tmul R S a b) =
      tmul R S (scale R.toGrading z a) (scale S.toGrading z b) :=
  scale_eval R S z a b

theorem left_grade (R : AlgebraGrading A) (S : AlgebraGrading B) :
    R.PreservesGrading (gra R S) (left R S) :=
  fun _ _ ha => by simpa only [add_zero] using! tmul_degree ha S.unit

theorem right_grade (R : AlgebraGrading A) (S : AlgebraGrading B) :
    S.PreservesGrading (gra R S) (right R S) :=
  fun _ _ hb => by simpa only [zero_add] using! tmul_degree R.unit hb

@[elab_as_elim]
theorem degree_induction {t : GradedTensor R S} (ht : t ∈ (gra R S).component i)
    {P : GradedTensor R S → Prop} (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (tmul : ∀ j k, i = j+k → ∀ a ∈ R.component j, ∀ b ∈ S.component k, P (tmul R S a b)) :
    P t :=
  on_tmul (L := R.toGrading) (M := S.toGrading) (P := P) ht zero add tmul

theorem maps_iff {f : GradedTensor R S →ₐ[ℂ] C} :
    (gra R S).PreservesGrading T f ↔
      R.PreservesGrading T (f.comp (left R S)) ∧ S.PreservesGrading T (f.comp (right R S)) := by
  refine ⟨fun h => ⟨h.comp (left_grade R S), h.comp (right_grade R S)⟩,
    fun ⟨hl, hr⟩ i t ht => ?_⟩
  change f t ∈ T.component i
  refine degree_induction ht (by simp) ?_ ?_
  · intro _ _ h h'; rw [map_add]; exact Submodule.add_mem _ h h'
  · rintro _ _ rfl a ha b hb
    rw [← left_right, map_mul]
    exact T.mul (hl ha) (hr hb)

private def extend (R : AlgebraGrading A) (S : AlgebraGrading B) (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C) :=
  lift R S (((LinearMap.mul ℂ C).comp f.toLinearMap).flip.comp g.toLinearMap).flip

private theorem extend_eval (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C)
    (a : A) (b : B) :
    extend R S f g (tmul R S a b) = f a * g b := rfl

def desc (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C) (h : R.GradedCommute S f g) :
    GradedTensor R S →ₐ[ℂ] C :=
  .ofLinearMap (extend R S f g)
    (by rw [← tmul_one, extend_eval]; simp)
    (by
      intro x y
      induction x using induction_right with
      | zero => simp
      | add => simp [*, add_mul]
      | on i a b hb =>
        induction y using induction with
        | zero => simp
        | add => simp [*, mul_add]
        | tmul a' b' =>
          rw [tmul_mul hb, extend_eval, extend_eval, extend_eval,
              map_mul, map_mul, mul_assoc, mul_assoc (f a), ← mul_assoc (g b),
              h.symm.mul_eq_sign_swap hb, mul_assoc _ (g b)])

section
variable (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C) (h : R.GradedCommute S f g)

theorem desc_tmul (a : A) (b : B) : desc f g h (tmul R S a b) = f a * g b := rfl

@[simp] theorem desc_left (a : A) : desc f g h (left R S a) = f a := by
  rw [left_apply, desc_tmul, map_one, mul_one]

@[simp] theorem desc_right (b : B) : desc f g h (right R S b) = g b := by
  rw [right_apply, desc_tmul, map_one, one_mul]

@[simp] theorem desc_comp_left : (desc f g h).comp (left R S) = f :=
  AlgHom.ext (desc_left f g h)

@[simp] theorem desc_comp_right : (desc f g h).comp (right R S) = g :=
  AlgHom.ext (desc_right f g h)

end

/-- Cross against the tensor product is detected on both factors. -/
theorem cross_iff {D : Type} [Ring D] [_root_.Algebra ℂ D]
    {f : GradedTensor R S →ₐ[ℂ] D} {g : C →ₐ[ℂ] D} :
    (gra R S).GradedCommute T f g ↔
      R.GradedCommute T (f.comp (left R S)) g ∧ S.GradedCommute T (f.comp (right R S)) g := by
  constructor
  · intro h
    exact ⟨fun _ _ _ _ h₁ h₂ => h (left_grade R S h₁) h₂,
      fun _ _ _ _ h₁ h₂ => h (right_grade R S h₁) h₂⟩
  · rintro ⟨hl, hr⟩ i j t x ht hx
    refine degree_induction ht (by simp) ?_ ?_
    · intro _ _ ih ih'
      rw [map_add, add_mul, ih, ih', mul_add, smul_add]
    · rintro _ _ rfl a ha b hb
      have e := hl ha hx
      have d := hr hb hx
      rw [AlgHom.comp_apply] at e d
      rw [← left_right, map_mul, mul_assoc, d, mul_smul_comm, ← mul_assoc,
        e, smul_mul_assoc, mul_assoc, smul_smul, mul_comm, add_koszulSign]

theorem isSuper (hr : R.Supercommutative) (hs : S.Supercommutative) :
    (gra R S).Supercommutative := by
  change (gra R S).GradedCommute (gra R S) (.id ..) (.id ..)
  rw [cross_iff, AlgHom.id_comp, AlgHom.id_comp]
  refine ⟨AlgebraGrading.GradedCommute.symm (cross_iff.mpr ?_), AlgebraGrading.GradedCommute.symm (cross_iff.mpr ?_)⟩ <;>
    rw [AlgHom.id_comp, AlgHom.id_comp]
  · refine ⟨?_, (cross R S).symm⟩
    intro i j x y hx hy
    rw [← map_mul, ← map_mul, hr hx hy, map_smul]
  · refine ⟨cross R S, ?_⟩
    intro i j x y hx hy
    rw [← map_mul, ← map_mul, hs hx hy, map_smul]

end GradedTensor

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.BigradedDG

namespace GradedTensor

variable {A B C : Type}
  [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
  {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C} {i j : Degree}

def chainCompatibleCx (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) :
    Complex ℂ (GradedTensor (underlyingGrading D) (underlyingGrading E)) :=
  tensorCx D.toComplex E.toComplex

theorem chainCompatible_d (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (a : A) (b : B) :
    (chainCompatibleCx D E).d (tmul _ _ a b) =
      tmul _ _ (D.d a) b + tmul _ _ (flipSign D.toGrading a) (E.d b) :=
  tensor_d D.toComplex E.toComplex a b

private theorem chainCompatible_level (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) :
    (chainCompatibleCx D E).toGrading = (gra (underlyingGrading D)
        (underlyingGrading E)).toGrading := rfl

theorem flip_tmul (R : AlgebraGrading A) (S : AlgebraGrading B) (a : A) (b : B) :
    flipSign (gra R S).toGrading (tmul R S a b) =
      tmul R S (flipSign R.toGrading a) (flipSign S.toGrading b) :=
  scale_tmul' R S minus a b

private theorem tmulD {D : DGAlgebra ℂ A} {E : DGAlgebra ℂ B}
    {b : B} (hb : b ∈ E.component i) (a a' : A) (b' : B) :
    tmul (underlyingGrading D) (underlyingGrading E) a b * tmul (underlyingGrading D)
      (underlyingGrading E) a' b' =
      tmul _ _ (a * scale D.toGrading (signElement i) a') (b*b') :=
  tmul_mul (R := underlyingGrading D) (S := underlyingGrading E) hb a a' b'

private theorem flip_prod (D : DGAlgebra ℂ A) (x y : A) :
    flipSign D.toGrading (x*y) = flipSign D.toGrading x * flipSign D.toGrading y :=
  (underlyingGrading D).scale_mul minus x y

private theorem d_signElement (D : DGAlgebra ℂ A) (i : Degree) (x : A) :
    D.d (scale D.toGrading (signElement i) x) = sign ℂ i • scale D.toGrading (signElement i)
      (D.d x) := by
  rw [scale_d, signElement_val, smul_smul, sign_sq, one_smul]

private theorem chainCompatible_mul (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B)
    (x y : GradedTensor (underlyingGrading D) (underlyingGrading E)) :
    (chainCompatibleCx D E).d (x*y) =
      (chainCompatibleCx D E).d x * y + flipSign (gra (underlyingGrading D)
          (underlyingGrading E)).toGrading x * (chainCompatibleCx D E).d y := by
  induction x using induction_right with
  | zero => simp
  | add =>
    simp only [map_add, add_mul, *]; abel
  | on i a b hb =>
    change b ∈ E.component i at hb
    induction y using induction with
    | zero => simp
    | add =>
      simp only [map_add, mul_add, *]; abel
    | tmul a' b' =>
      rw [tmulD hb, chainCompatible_d, chainCompatible_d, chainCompatible_d, flip_tmul]
      simp only [underlyingGrading_levels, d_mul, add_mul, mul_add]
      rw [tmulD hb, tmulD (E.d_mem hb), signElement_add, signElement_step, RationalRep.mul,
        d_signElement, flip_prod, flipSign_on hb]
      simp only [map_smul, smul_mul_assoc, mul_smul_comm, tmulD hb, map_add,
        flipSign, scale_comm _ minus (signElement i), LinearMap.add_apply, LinearMap.smul_apply]
      abel

def dg (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) :
    DGAlgebra ℂ (GradedTensor (underlyingGrading D) (underlyingGrading E)) where
  toComplex := chainCompatibleCx D E
  one_mem := (gra (underlyingGrading D) (underlyingGrading E)).unit
  mul_mem := (gra (underlyingGrading D) (underlyingGrading E)).mul
  leibniz i x hx y := by
    rw [chainCompatible_mul, ← chainCompatible_level, flipSign_on hx, smul_mul_assoc]

@[simp] theorem underlyingGrading_dg (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) :
    underlyingGrading (dg D E) = gra (underlyingGrading D) (underlyingGrading E) := rfl

theorem d_tmul (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (a : A) (b : B) :
    (dg D E).d (tmul _ _ a b) =
      tmul _ _ (D.d a) b + tmul _ _ (flipSign D.toGrading a) (E.d b) :=
  chainCompatible_d D E a b

theorem pair_dg (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) :
    IsChainPairing D.toComplex E.toComplex (dg D E).toComplex (tmul _ _) :=
  ⟨fun _ _ _ _ => tmul_degree (R := underlyingGrading D) (S := underlyingGrading E), d_tmul D E⟩

theorem d_left (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (a : A) :
    (dg D E).d (left _ _ a) = left _ _ (D.d a) := by
  simp [left_apply, d_tmul]

theorem d_right (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) (b : B) :
    (dg D E).d (right _ _ b) = right _ _ (E.d b) := by
  simp [right_apply, d_tmul, flipSign_on D.one_mem]

theorem left_dg (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) :
    IsDGMap D (dg D E) (left _ _) :=
  ⟨by rw [underlyingGrading_dg]; exact left_grade _ _, fun a => (d_left D E a).symm⟩

theorem right_dg (D : DGAlgebra ℂ A) (E : DGAlgebra ℂ B) :
    IsDGMap E (dg D E) (right _ _) :=
  ⟨by rw [underlyingGrading_dg]; exact right_grade _ _, fun b => (d_right D E b).symm⟩

variable {D : DGAlgebra ℂ A} {E : DGAlgebra ℂ B} {F : DGAlgebra ℂ C}

theorem dmap_iff {f : GradedTensor (underlyingGrading D) (underlyingGrading E) →ₐ[ℂ] C} :
    IsDGMap (dg D E) F f ↔
      IsDGMap D F (f.comp (left _ _)) ∧ IsDGMap E F (f.comp (right _ _)) := by
  refine ⟨fun h => ⟨h.comp (left_dg D E), h.comp (right_dg D E)⟩, fun ⟨hl, hr⟩ => ?_⟩
  have h : (underlyingGrading (dg D E)).PreservesGrading (underlyingGrading F) f := by
    rw [underlyingGrading_dg, maps_iff]
    exact ⟨hl.graded, hr.graded⟩
  refine ⟨h, fun x => ?_⟩
  induction x using induction with
  | zero => simp
  | add => simp [*]
  | tmul a b =>
    have ea := hl.d a
    have eb := hr.d b
    simp only [AlgHom.comp_apply] at ea eb
    have hs : ∀ x, f (flipSign (dg D E).toGrading x) = flipSign F.toGrading (f x) :=
      h.scale minus
    rw [← left_right, d_mul, d_left, d_right,
        map_add, map_mul, map_mul, map_mul, d_mul, hs, ea, eb]

theorem desc_dg (f : A →ₐ[ℂ] C) (g : B →ₐ[ℂ] C) (h : (underlyingGrading D).GradedCommute
      (underlyingGrading E) f g)
    (hf : IsDGMap D F f) (hg : IsDGMap E F g) :
    IsDGMap (dg D E) F (desc f g h) := by
  rw [dmap_iff, desc_comp_left, desc_comp_right]
  exact ⟨hf, hg⟩

end GradedTensor

variable {A B C : Type}
  [Ring A] [_root_.Algebra ℂ A] [Ring B] [_root_.Algebra ℂ B] [Ring C] [_root_.Algebra ℂ C]
  {R : AlgebraGrading A} {S : AlgebraGrading B} {T : AlgebraGrading C} {i j : Degree}

def PreservesParity (R : AlgebraGrading A) (S : AlgebraGrading B) (f : A →ₐ[ℂ] B) : Prop :=
  ∀ i x, f (scale R.toGrading (signElement i) x) = scale S.toGrading (signElement i) (f x)

theorem AlgebraGrading.PreservesGrading.preservesParity {f : A →ₐ[ℂ] B}
    (h : R.PreservesGrading S f) :
    PreservesParity R S f :=
  fun i => h.scale (signElement i)

theorem AlgebraGrading.GradedCommute.pre {D : Type} [Ring D] [_root_.Algebra ℂ D]
    {f : A →ₐ[ℂ] D} {g : B →ₐ[ℂ] D} (h : R.GradedCommute S f g)
    {q : C →ₐ[ℂ] B} (hq : PreservesParity T S q) :
    R.GradedCommute T f (g.comp q) :=
  AlgebraGrading.cross_iff.mpr (fun i _ hx y => by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, h.mul_eq_sign_swap hx, hq i y])

namespace GradedTensor

variable {A' B' : Type}
  [Ring A'] [_root_.Algebra ℂ A'] [Ring B'] [_root_.Algebra ℂ B']
  {R' : AlgebraGrading A'} {S' : AlgebraGrading B'}

def bimap (f : A →ₐ[ℂ] A') (g : B →ₐ[ℂ] B')
    (hf : PreservesParity R R' f) (hg : PreservesParity S S' g) :
    GradedTensor R S →ₐ[ℂ] GradedTensor R' S' :=
  desc ((left R' S').comp f) ((right R' S').comp g)
    ((((cross R' S').pre hg).symm.pre hf).symm)

theorem bimap_tmul (f : A →ₐ[ℂ] A') (g : B →ₐ[ℂ] B')
    (hf : PreservesParity R R' f) (hg : PreservesParity S S' g) (a : A) (b : B) :
    bimap f g hf hg (tmul R S a b) = tmul R' S' (f a) (g b) := by
  rw [bimap, desc_tmul, AlgHom.comp_apply, AlgHom.comp_apply, left_right]

end GradedTensor

end

end OAI.RepresentationTheory.Graded

/-! Signed tensor of two bilinear maps. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open OAI.CategoryTheory.BigradedDG

variable {U V W X Y Z : Type}
  [AddCommGroup U] [Module ℂ U]
  [AddCommGroup V] [Module ℂ V]
  [AddCommGroup W] [Module ℂ W]
  [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
  {i j : Degree} {L : Grading ℂ X} {M : Grading ℂ V}
  (b : U →ₗ[ℂ] V →ₗ[ℂ] W) (c : X →ₗ[ℂ] Y →ₗ[ℂ] Z)

private def tensorAux (M : Grading ℂ V) (i : Degree) :
    X →ₗ[ℂ] U →ₗ[ℂ] V ⊗[ℂ] Y →ₗ[ℂ] W ⊗[ℂ] Z :=
  LinearMap.mk₂ ℂ (fun x u =>
    TensorProduct.map (b u ∘ₗ scale M (signElement i)) (c x))
    (by simp [TensorProduct.map_add_right])
    (by simp [TensorProduct.map_smul_right])
    (by simp [LinearMap.add_comp, TensorProduct.map_add_left])
    (by simp [LinearMap.smul_comp, TensorProduct.map_smul_left])

/-- Signed tensor of bilinear maps. The level arguments are the two middle factors, in crossing
order. -/
def tensorPair (L : Grading ℂ X) (M : Grading ℂ V)
    (b : U →ₗ[ℂ] V →ₗ[ℂ] W) (c : X →ₗ[ℂ] Y →ₗ[ℂ] Z) :
    U ⊗[ℂ] X →ₗ[ℂ] V ⊗[ℂ] Y →ₗ[ℂ] W ⊗[ℂ] Z :=
  TensorProduct.lift (L.sumMaps (N := U →ₗ[ℂ] V ⊗[ℂ] Y →ₗ[ℂ] W ⊗[ℂ] Z) (tensorAux b c M)).flip

theorem tensor_left {x : X} (hx : x ∈ L.component i) (u : U) (v : V) (y : Y) :
    tensorPair L M b c (u ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y) =
      b u (scale M (signElement i) v) ⊗ₜ[ℂ] c x y := by
  rw [tensorPair, TensorProduct.lift.tmul, LinearMap.flip_apply, L.sumMaps_apply hx]
  rfl

theorem tensor_right {v : V} (hv : v ∈ M.component i) (u : U) (x : X) (y : Y) :
    tensorPair L M b c (u ⊗ₜ[ℂ] x) (v ⊗ₜ[ℂ] y) =
      b u v ⊗ₜ[ℂ] c (scale L (signElement i) x) y := by
  induction x using L.induction with
  | A => simp [*, TensorProduct.tmul_add]
  | H j x hx =>
    rw [tensor_left _ _ hx, scale_signElement hv, scale_signElement hx, map_smul, map_smul,
      LinearMap.smul_apply, TensorProduct.smul_tmul, koszulSign_comm]

@[elab_as_elim] theorem tensor_ind_left (L : Grading ℂ U) (t : U ⊗[ℂ] V)
    {P : U ⊗[ℂ] V → Prop}
    (_zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (tmul : ∀ (i : Degree) (u : U) (v : V), u ∈ L.component i → P (u ⊗ₜ[ℂ] v)) :
    P t := by
  induction t with
  | add _ _ h h' => exact add _ _ h h'
  | tmul u v =>
    induction u using L.induction with
    | H i u h => exact tmul i u v h
    | A _ _ h h' => rw [TensorProduct.add_tmul]; exact add _ _ h h'

@[elab_as_elim] theorem tensor_ind_right (M : Grading ℂ V) (t : U ⊗[ℂ] V)
    {P : U ⊗[ℂ] V → Prop}
    (_zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y))
    (tmul : ∀ (i : Degree) (u : U) (v : V), v ∈ M.component i → P (u ⊗ₜ[ℂ] v)) :
    P t := by
  induction t with
  | add _ _ h h' => exact add _ _ h h'
  | tmul u v =>
    induction v using M.induction with
    | H i v h => exact tmul i u v h
    | A _ _ h h' => rw [TensorProduct.tmul_add]; exact add _ _ h h'

variable {b c}

theorem Graded₂.tensorPair {LU : Grading ℂ U} {LW : Grading ℂ W}
    {LY : Grading ℂ Y} {LZ : Grading ℂ Z}
    (hb : Graded₂ LU M LW b) (hc : Graded₂ L LY LZ c) :
    Graded₂ (tensorL LU L) (tensorL M LY) (tensorL LW LZ) (tensorPair L M b c) := by
  rw [graded₂_iff]
  intro z x y
  induction x using tensor_ind_right L with
  | _zero => simp
  | add => simp [*]
  | tmul i u x hx =>
    induction y with
    | add => simp [*]
    | tmul =>
      rw [tensor_left _ _ hx, scale_tmul, scale_tmul, scale_tmul,
        tensor_left _ _ (scale_graded _ z hx),
        graded₂_iff.mp hb, graded₂_iff.mp hc, scale_comm M z]

theorem tensor_flip (L : Grading ℂ U) (M : Grading ℂ V) (x : U) (y : V) :
    flipSign (tensorL L M) (x ⊗ₜ[ℂ] y) =
      flipSign L x ⊗ₜ[ℂ] flipSign M y :=
  scale_tmul _ _ _ _ _

theorem Graded₂.flip {LU : Grading ℂ U} {LW : Grading ℂ W}
    (h : Graded₂ LU M LW b) (x : U) (y : V) :
    flipSign LW (b x y) = b (flipSign LU x) (flipSign M y) :=
  graded₂_iff.mp h minus x y

theorem d_signElement (C : Complex ℂ U) (i : Degree) (x : U) :
    C.d (scale C.toGrading (signElement i) x) = sign ℂ i • scale C.toGrading (signElement i)
      (C.d x) := by
  rw [scale_d, signElement_val, smul_smul, sign_sq, one_smul]

theorem IsChainPairing.tensorPair {A : Complex ℂ U} {B : Complex ℂ V} {C : Complex ℂ W}
    {D : Complex ℂ X} {E : Complex ℂ Y} {F : Complex ℂ Z}
    (hb : IsChainPairing A B C b) (hc : IsChainPairing D E F c) :
    IsChainPairing (tensorCx A D) (tensorCx B E) (tensorCx C F)
      (tensorPair D.toGrading B.toGrading b c) where
  grade := hb.grade.tensorPair hc.grade
  d x y := by
    induction x using tensor_ind_right D.toGrading with
    | _zero => simp
    | add => simp only [map_add, LinearMap.add_apply, *]; abel
    | tmul i u x hx =>
      induction y with
      | add => simp only [map_add, *]; abel
      | tmul =>
        rw [tensor_left _ _ hx, tensor_d, tensor_d, tensor_d,
          tensorCx_levels, tensor_flip, hb.d, hc.d, hb.grade.flip, d_signElement]
        rw [map_add, LinearMap.add_apply,
          tensor_left _ _ hx, tensor_left _ _ (D.d_mem hx),
          signElement_add, signElement_step, RationalRep.mul]
        rw [map_add, tensor_left _ _ (scale_graded _ minus hx),
          tensor_left _ _ (scale_graded _ minus hx), flipSign_on hx]
        simp only [flipSign, scale_comm _ minus (signElement i),
          TensorProduct.add_tmul, TensorProduct.tmul_add, map_smul,
          LinearMap.smul_apply, TensorProduct.smul_tmul]
        abel

variable {S T : Type} [Ring S] [_root_.Algebra ℂ S] [Ring T] [_root_.Algebra ℂ T]

theorem GradedTensor.mul_tensor (R : AlgebraGrading S) (P : AlgebraGrading T)
    (x y : GradedTensor R P) :
    x * y = tensorPair P.toGrading R.toGrading
      (LinearMap.mul ℂ S) (LinearMap.mul ℂ T) x y := by
  let z : GradedTensor R P →ₗ[ℂ] GradedTensor R P →ₗ[ℂ] GradedTensor R P :=
    tensorPair P.toGrading R.toGrading (LinearMap.mul ℂ S) (LinearMap.mul ℂ T)
  change x*y = z x y
  induction x using GradedTensor.induction_right with
  | zero => simp
  | add => simp [add_mul, *]
  | on i a b hb =>
    induction y using GradedTensor.induction with
    | zero => simp
    | add => simp [mul_add, *]
    | tmul a' b' =>
      rw [GradedTensor.tmul_mul hb]
      exact (tensor_left (LinearMap.mul ℂ S) (LinearMap.mul ℂ T)
        (M := R.toGrading) hb a a' b').symm

theorem GradedTensor.mul_eq_tensor (R : AlgebraGrading S) (P : AlgebraGrading T) :
    LinearMap.mul ℂ (GradedTensor R P) =
      tensorPair P.toGrading R.toGrading (LinearMap.mul ℂ S) (LinearMap.mul ℂ T) := by
  apply LinearMap.ext; intro x
  apply LinearMap.ext; intro y
  exact GradedTensor.mul_tensor R P x y

end

end OAI.RepresentationTheory.Graded
