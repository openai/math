import OAI.RepresentationTheory.CurrentAlgebra.LogarithmicDerivative
import OAI.RepresentationTheory.Graded.MatrixCoefficients
import OAI.RepresentationTheory.Graded.SemidirectProduct

/-!
The Euler contraction and the graded augmentation give a quasi-isomorphism for the cofree
coefficients.
-/

/-! Scalar augmentation of forms. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G N : Type} [Group G] [Group N] {O : CoordinateRing G}

namespace DilationGroup
variable (R : DilationGroup N)

def aug (p : Prop) : R.Form p →ₐ[ℂ] ℂ :=
  R.formLift p 0 ⟨rfl, by simp⟩ (by simp)

@[simp] theorem aug_tau (p : Prop) (f : R.O) : R.aug p (R.tau p f) = 0 := by
  simp [aug]

theorem dmap_aug (p : Prop) : IsDGMap (R.form p) scalarDG (R.aug p) := by
  apply dmap_formLift
  exact ⟨fun _ _ _ => Submodule.zero_mem _, rfl, by simp⟩

end DilationGroup

namespace ReductiveAction
variable {R : DilationGroup N} (J : ReductiveAction R O)

@[simp] theorem aug_forms (p : Prop) (g : G) (x : R.Form p) :
    R.aug p (J.forms p g x) = R.aug p x := by
  have e : (R.aug p).comp ((J.equivariantDGA p).acts.hom g) = R.aug p := by
    apply (R.tau_gen p).ext
    intro f
    change R.aug p (J.forms p g (R.tau p f)) = _
    rw [forms_tau, DilationGroup.aug_tau, DilationGroup.aug_tau]
  exact DFunLike.congr_fun e x

theorem gradedAugmentation (p : Prop) : GradedAugmentation (J.equivariantDGA p) (R.aug p) where
  dmap := R.dmap_aug _
  maps g x := J.aug_forms p g x
  degree_zero_scalar x hx := by
    obtain ⟨c, rfl⟩ := CurrentAlgebra.component_zero (m := 0) J.positive hx
    rw [← Algebra.algebraMap_eq_smul_one, AlgHom.commutes]; rfl

end ReductiveAction

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open CurrentAlgebra GradedTensor
open OAI.CategoryTheory.BigradedDG (koszulSign_comm koszulSign_sq)

theorem GradedTensor.derives_left
    {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    {R : AlgebraGrading A} {S : AlgebraGrading B} (sup : (gra R S).Supercommutative)
    {k : Degree} {d : A →ₗ[ℂ] GradedTensor R S}
    (hs : Shift R.toGrading (gra R S).toGrading k d)
    (hm : ∀ a b, d (a*b) = d a * left R S b +
      scale (gra R S).toGrading (signElement k) (left R S a) * d b) :
    ∃ D, (gra R S).IsGradedDerivation k D ∧ (∀ a, D (left R S a) = d a) ∧
      ∀ b, D (right R S b) = 0 := by
  let D := lift R S ((LinearMap.mul ℂ (GradedTensor R S)).compl₁₂ d (right R S).toLinearMap)
  have t (a b) : D (tmul R S a b) = d a * right R S b := rfl
  have e : d 1 = 0 := by
    have := hm 1 1
    rw [map_one (left R S), mul_one, mul_one, (gra R S).scale_unit, one_mul] at this
    simpa using this.symm
  refine ⟨D,⟨?_,?_⟩, fun a => by rw [left_apply,t,map_one (right R S),mul_one],
    fun b => by rw [right_apply,t,e,zero_mul]⟩
  · intro i x hx
    refine degree_induction hx (by simp)
      (fun _ _ ha hb => by rw [map_add]; exact Submodule.add_mem _ ha hb) ?_
    · rintro _ _ rfl _ ha _ hb
      rw [t, add_right_comm]
      exact (gra R S).mul (hs ha) (right_grade R S hb)

  · intro x y
    induction x using induction_right with
    | zero => simp
    | add => simp only [add_mul,map_add, *]; abel
    | on i a b hb =>
      induction y using GradedTensor.induction with
      | zero => simp
      | add => simp only [mul_add,map_add, *]; abel
      | tmul a' b' =>
        rw [tmul_mul hb, t, t, t, hm, map_mul,
          ← left_right, ← left_right, (gra R S).scale_mul, add_mul]
        congr 1
        · rw [mul_assoc (d a) (right _ _ b),
            ← mul_assoc (right _ _ b),
            (GradedTensor.cross R S).symm.mul_eq_sign_swap hb]
          simp only [mul_assoc]
        · have hh : right R S b ∈ (gra R S).component i := right_grade R S hb
          rw [scale_signElement hh, mul_assoc _ (_ • _),
            smul_mul_assoc, ← mul_assoc (right _ _ b),
            sup.mul_eq_sign_swap hh (d a'), shift_iff.mp hs,
            character_signElement]
          simp only [smul_mul_assoc, smul_smul, koszulSign_comm k i, koszulSign_sq, one_smul,
              mul_assoc]

section
variable {A : Type} [Ring A] [_root_.Algebra ℂ A]
    {D : DGAlgebra ℂ A} {ι : A →ₗ[ℂ] A}

private def eulerSub (h : (underlyingGrading D).IsGradedDerivation (-step) ι) : Subalgebra ℂ A where
  carrier := {x | D.d (ι x) + ι (D.d x) = euler (underlyingGrading D).toGrading x}
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    simp only [map_add, ← hx, ← hy]
    abel
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    have ps : signElement (-step) = minus := by ext <;> simp [signElement,minus]
    have hm (a b) : ι (a*b) = ι a * b + flipSign D.toGrading a * ι b := by
      rw [h.mul, ps]; rfl
    have fg : flipSign D.toGrading (ι x) = -ι (flipSign D.toGrading x) := by
      have := h.scale_d minus x
      rw [character_minus, show sign ℂ (-step) = -1 by simp [sign]] at this
      simpa using this
    rw [euler_mul (underlyingGrading D), ← hx, ← hy]
    simp only [hm, d_mul, map_add, fg, flipSign_d, flipSign_flipSign, neg_mul, mul_add, add_mul]
    abel
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq, h.scalar, (derives_d D).scalar, map_zero,
      euler_on ((underlyingGrading D).scalar c)]
    simp

private theorem eulerSub_d (h : (underlyingGrading D).IsGradedDerivation (-step) ι) {x : A}
    (hx : x ∈ eulerSub h) : D.d x ∈ eulerSub h := by
  change D.d _ + _ = euler D.toGrading _ at hx ⊢
  rw [D.d_sq, euler_shift D.d_mem, ← hx, map_add, D.d_sq]
  simp

end

namespace DilationGroup
variable {N : Type} [Group N] (R : DilationGroup N)

abbrev coordDG := R.gra.zeroDifferential

abbrev translate := R.regular.right

theorem translation : R.EquivariantAlgebra R.coordDG R.translate where
  compatibleAction := ⟨R.compat_right, fun _ _ => (map_zero _).symm⟩
  acts := acts_pull ..

abbrev DeRhamAlgebra := GradedTensor (underlyingGrading (R.form True)) (underlyingGrading R.coordDG)

def deRhamAlgebra : DGAlgebra ℂ R.DeRhamAlgebra := R.centralTwistingCochain_tau.dg R.translation

abbrev includeCoordinates : R.O →ₐ[ℂ] R.DeRhamAlgebra :=
  right (underlyingGrading (R.form True)) (underlyingGrading R.coordDG)

abbrev includeForms : R.Form True →ₐ[ℂ] R.DeRhamAlgebra :=
  left (underlyingGrading (R.form True)) (underlyingGrading R.coordDG)

variable {ι : Type} [Fintype ι]

theorem d_includeCoordinates {f : R.O} {c e : ι → R.O} (h : CoproductExpansion f c e) :
    R.deRhamAlgebra.d (R.includeCoordinates f) = ∑ i, R.includeForms (R.tau True (c i)) *
      R.includeCoordinates (e i) := by
  have dh := R.centralTwistingCochain_tau.d_right R.translation (h.right_orbitExpansion R.regular)
  rw [show R.coordDG.d f = 0 from rfl, map_zero, zero_add] at dh
  exact dh

/-- Pointwise equality in the coefficient factor. -/
private def evaluateAt (x : N) : R.DeRhamAlgebra →ₗ[ℂ] R.Form True :=
  (evalTensor x) ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap

private theorem evaluateAt_pair (x : N) (a : R.Form True) (f : R.O) :
    R.evaluateAt x (R.includeForms a * R.includeCoordinates f) = ev x f • a := by
  rw [includeForms, includeCoordinates, left_right]
  rfl

private theorem evaluateAt_ext {u v : R.DeRhamAlgebra} (h : ∀ x, R.evaluateAt x u =
      R.evaluateAt x v) :
    u = v :=
  (TensorProduct.comm ℂ (R.Form True) _).injective (evalTensor_ext h)

private theorem evaluateAt_mul (x : N) (u : R.DeRhamAlgebra) (f : R.O) :
    R.evaluateAt x (u * R.includeCoordinates f) = ev x f • R.evaluateAt x u := by
  induction u using GradedTensor.induction with
  | zero => simp
  | add => simp only [add_mul,map_add,smul_add, *]
  | tmul a g =>
    rw [← left_right]
    change R.evaluateAt x (R.includeForms a * R.includeCoordinates g * _) =
      _ • R.evaluateAt x (R.includeForms a * R.includeCoordinates g)
    rw [mul_assoc, ← map_mul, evaluateAt_pair, evaluateAt_pair, map_mul, smul_smul, mul_comm]

private theorem evaluateAt_d (x : N) (f : R.O) :
    R.evaluateAt x (R.deRhamAlgebra.d (R.includeCoordinates f)) = R.tau True (leftTrans R x f) := by
  obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
  simp [R.d_includeCoordinates h, evaluateAt_pair, cop_left h]

theorem includeForms_tau {f : R.O} {c e : ι → R.O} (h : CoproductExpansion f c e) :
    R.includeForms (R.tau True f) = ∑ i, R.deRhamAlgebra.d (R.includeCoordinates (c i)) *
      R.includeCoordinates (antipode R (e i)) := by
  refine evaluateAt_ext _ fun x => ?_
  have hx : leftTrans R x (leftTrans R x⁻¹ f) = f := ev_ext fun y => by simp [ev_leftTrans]
  rw [← show R.includeForms (R.tau True f) * R.includeCoordinates 1 = R.includeForms (R.tau True f) by simp,
    evaluateAt_pair, map_one, one_smul]
  simp [evaluateAt_mul, evaluateAt_d, ← congrArg (R.tau True) hx, cop_left h, ev_antipode]

theorem includeCoordinates_gen (A : Subalgebra ℂ R.DeRhamAlgebra)
    (h : ∀ f, R.includeCoordinates f ∈ A) (hd : ∀ f, R.deRhamAlgebra.d (R.includeCoordinates f) ∈ A)
    (x : R.DeRhamAlgebra) : x ∈ A := by
  have dry (a : R.Form True) : R.includeForms a ∈ A := by
    induction a using (R.tau_gen True).induction with
    | add => rw [map_add]; exact A.add_mem ‹_› ‹_›
    | mul => rw [map_mul]; exact A.mul_mem ‹_› ‹_›
    | scalar => rw [AlgHom.commutes]; exact A.algebraMap_mem _
    | gen f =>
      obtain ⟨_, _, _, _, hc⟩ := R.regular.coproductExpansion f
      rw [R.includeForms_tau hc]
      exact sum_mem fun _ _ => A.mul_mem (hd _) (h _)
  induction x using GradedTensor.induction with
  | zero => exact A.zero_mem
  | add => exact A.add_mem ‹_› ‹_›
  | tmul a b => rw [← left_right]; exact A.mul_mem (dry a) (h b)

theorem includeCoordinates_graded :
    R.gra.PreservesGrading (underlyingGrading R.deRhamAlgebra) R.includeCoordinates :=
  right_grade (underlyingGrading (R.form True)) (underlyingGrading R.coordDG)

theorem includeForms_graded :
    (R.algebraGrading True).PreservesGrading (underlyingGrading R.deRhamAlgebra) R.includeForms :=
  left_grade (underlyingGrading (R.form True)) (underlyingGrading R.coordDG)

theorem deRhamAlgebra_super : (underlyingGrading R.deRhamAlgebra).Supercommutative :=
  GradedTensor.isSuper (R := underlyingGrading (R.form True)) (S := underlyingGrading R.coordDG)
    (R.form_super True trivial) R.super

private theorem interior :
    ∃ d : R.DeRhamAlgebra →ₗ[ℂ] R.DeRhamAlgebra,
      (underlyingGrading R.deRhamAlgebra).IsGradedDerivation (-step) d ∧
      (∀ f, d (R.includeForms (R.tau True f)) = R.includeCoordinates (logDerivL R f)) ∧
      (∀ f, d (R.includeCoordinates f) = 0) := by
  have sh : Shift R.shifted (underlyingGrading R.deRhamAlgebra).toGrading (-step)
      (R.includeCoordinates.toLinearMap ∘ₗ logDerivL R) :=
    fun _ _ hf => R.includeCoordinates_graded (graded_logDerivL (mem_shiftGrading.mp hf))
  obtain ⟨d, e, s, m⟩ := R.form_skew True R.includeForms_graded (fun _ => R.deRhamAlgebra_super)
    (tangentCondition_logDerivL.post _) sh
  obtain ⟨D, r, l, t⟩ :=
    GradedTensor.derives_left (R := underlyingGrading (R.form True))
      (S := underlyingGrading R.coordDG)
    R.deRhamAlgebra_super s m
  exact ⟨D, r, fun f => (l _).trans (e f), t⟩

theorem deRhamAlgebra_euler :
    ∃ d : R.DeRhamAlgebra →ₗ[ℂ] R.DeRhamAlgebra,
      (underlyingGrading R.deRhamAlgebra).IsGradedDerivation (-step) d ∧
      ∀ x, R.deRhamAlgebra.d (d x) + d (R.deRhamAlgebra.d x) =
        euler R.deRhamAlgebra.toGrading x := by
  obtain ⟨d, r, l, t⟩ := R.interior
  have hr (f : R.O) : R.includeCoordinates f ∈ eulerSub r := by
    obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
    change _ + _ = _
    rw [t, map_zero, zero_add, R.d_includeCoordinates h]
    have eu := euler_graded R.includeCoordinates_graded f
    rw [← logDerivL_contract h] at eu
    simpa [r.mul, l, t] using eu.symm
  exact ⟨d, r, R.includeCoordinates_gen _ hr fun f => eulerSub_d _ (hr f)⟩

end DilationGroup

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

open CurrentAlgebra

namespace DilationGroup
variable {N : Type} [Group N] (R : DilationGroup N) (p : Prop)

abbrev RegularForms := (R.Form p) ⊗[ℂ] (R.O)

def regularForms : Complex ℂ (R.RegularForms p) :=
  (R.twistingCochain_tau p).cx R.translation.compatibleAction

def constantForms : ℂ →ₗ[ℂ] R.RegularForms p :=
  LinearMap.toSpanSingleton ℂ _ (1 ⊗ₜ[ℂ] 1)

theorem constantForms_apply (z : ℂ) : R.constantForms p z = z • (1 ⊗ₜ[ℂ] 1) := rfl

theorem constantForms_chainCompatible :
    ChainCompatible scalarDG.toComplex (R.regularForms p) (R.constantForms p) where
  grade := by
    intro i x hx
    by_cases hi : i = 0
    · subst i; exact Submodule.smul_mem _ _ (degree_tmul (R.form p).one_mem R.gra.unit)
    · rw [scalarDG_vanishes hi hx, map_zero]
      exact Submodule.zero_mem _
  d x := by
    rw [scalarDG_d, map_zero]
    change _ = (R.regularForms p).d (x • (1 ⊗ₜ[ℂ] 1))
    have :=
      (R.twistingCochain_tau p).d_tmul_inv R.translation.compatibleAction 1 R.translation.acts.one
    rw [show R.coordDG.d 1 = 0 from rfl, (derives_d (R.form p)).unit] at this
    simp [regularForms, this]

def evaluateUnit : R.RegularForms p →ₗ[ℂ] ℂ :=
  (R.aug p).toLinearMap ∘ₗ contractRight (ev 1).toLinearMap

theorem evaluateUnit_tmul (a : R.Form p) (f : R.O) :
    R.evaluateUnit p (a ⊗ₜ[ℂ] f) = ev 1 f * R.aug p a := by simp [evaluateUnit]

theorem evaluateUnit_constantForms (z : ℂ) : R.evaluateUnit p (R.constantForms p z) = z := by
  change R.evaluateUnit p (z • (1 ⊗ₜ[ℂ] 1)) = _
  simp [evaluateUnit_tmul]

theorem evaluateUnit_d (x : R.RegularForms p) : R.evaluateUnit p ((R.regularForms p).d x) = 0 := by
  induction x using TensorProduct.inductionOn with
  | add => simp [*]
  | tmul a f =>
    obtain ⟨_, _, _, _, h⟩ := R.regular.coproductExpansion f
    rw [regularForms, (R.twistingCochain_tau p).d_tmul R.translation.compatibleAction a
        (h.right_orbitExpansion R.regular)]
    simp [evaluateUnit_tmul, (R.dmap_aug p).d, show R.coordDG.d f = 0 from rfl]

theorem quasiIso_constantForms
    (cycles : ∀ i, ∀ x ∈ (R.regularForms p).component i, (R.regularForms p).d x = 0 →
      ∃ c y, R.constantForms p c + (R.regularForms p).d y = x) :
    QuasiIso scalarDG.toComplex (R.regularForms p) (R.constantForms p) := by
  apply QuasiIso.of_coneExact (R.constantForms_chainCompatible p)
  intro i c x _ hx _ e
  have : c = 0 := by rw [← R.evaluateUnit_constantForms p c,e,R.evaluateUnit_d]
  subst c
  obtain ⟨a, b, g⟩ := cycles i x hx (by rw [← e, map_zero])
  exact ⟨a, b, rfl, g⟩

theorem regularForms_weight_zero (h : R.Positive) {i : Degree} (z : i.2 = 0) {x : R.RegularForms p}
    (hx : x ∈ (R.regularForms p).component i) : x ∈ (R.constantForms p).range := by
  refine on_tmul (L := (R.form p).toGrading) (M := R.levels) hx (by simp)
    (fun _ _ => Submodule.add_mem _) ?_
  rintro j k rfl a ha f hf
  by_cases e : a = 0
  · simp [e]
  by_cases g : f = 0
  · simp [g]
  obtain ⟨d, n, rfl, hd, _⟩ := positive_component h p ha e
  obtain ⟨m, rfl⟩ := R.within hf g
  rw [Prod.snd_add, bidegree_Q, loop_Q] at z
  obtain rfl : d = 0 := by omega
  obtain rfl : m = 0 := by omega
  obtain ⟨c, rfl⟩ := component_zero h ha
  rw [Nat.cast_zero, loop_zero] at hf
  refine ⟨c * ev 1 f, ?_⟩
  rw [constantForms_apply, TensorProduct.smul_tmul, mul_smul, ← TensorProduct.tmul_smul,
      R.positive_scalar h hf, TensorProduct.tmul_smul]

theorem deRhamAlgebra_quasiIso (h : R.Positive) :
    QuasiIso scalarDG.toComplex (R.regularForms True) (R.constantForms True) := by
  apply quasiIso_constantForms
  intro i x hx z
  by_cases w : i.2 = 0
  · obtain ⟨c, hc⟩ := R.regularForms_weight_zero True h w hx
    exact ⟨c, 0, by rw [hc, map_zero, add_zero]⟩
  obtain ⟨d, _, hd⟩ := R.deRhamAlgebra_euler
  change R.DeRhamAlgebra at x
  have := hd x
  change x ∈ R.deRhamAlgebra.component i at hx
  change R.deRhamAlgebra.d x = 0 at z
  rw [z, map_zero, add_zero, euler_on hx] at this
  have nz : (i.2 : ℂ) / 2 ≠ 0 := by simpa using w
  refine ⟨0, ((i.2 : ℂ) / 2)⁻¹ • d x, ?_⟩
  rw [map_zero, zero_add]
  change R.deRhamAlgebra.d _ = x
  rw [map_smul, this, inv_smul_smul₀ nz]

end DilationGroup

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable
    {U V W : Type}
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable {N N' G G' P P' : Type} [Group N] [Group N'] [Group G] [Group G']
    [Group P] [Group P'] {R : DilationGroup N} {R' : DilationGroup N'} {O : CoordinateRing G}
      {O' : CoordinateRing G'}
    {S : DilationGroup P} {S' : DilationGroup P'}

theorem quasiIso_assoc
    {L : Grading ℂ U} {M : Grading ℂ V} {T : Grading ℂ W}
    {F : Complex ℂ ((U ⊗[ℂ] V) ⊗[ℂ] W)} {H : Complex ℂ (U ⊗[ℂ] (V ⊗[ℂ] W))}
    (fl : F.toGrading = tensorL (tensorL L M) T)
    (hl : H.toGrading = tensorL L (tensorL M T))
    (e : ∀ u v w, TensorProduct.assoc ℂ U V W (F.d ((u ⊗ₜ[ℂ] v) ⊗ₜ[ℂ] w)) =
      H.d (u ⊗ₜ[ℂ] (v ⊗ₜ[ℂ] w))) :
    QuasiIso F H (TensorProduct.assoc ℂ _ _ _).toLinearMap := by
  refine QuasiIso.bij ⟨?_, ?_⟩ (TensorProduct.assoc ℂ _ _ _).bijective
  · rw [fl, hl]
    apply graded_iff.mpr
    intro z t
    induction t with
    | add => simp only [map_add, *]
    | tmul a w =>
      induction a with
      | add => simp only [TensorProduct.add_tmul,map_add, *]
      | tmul => simp [scale_tmul]
  · intro t
    induction t with
    | add => simp only [map_add, *]
    | tmul a w =>
      induction a with
      | add => simp only [TensorProduct.add_tmul,map_add, *]
      | tmul => exact e ..

namespace DilationGroup
variable (R : DilationGroup N) (V)

abbrev cofree := R.O ⊗[ℂ] V

def cofreeAct : RationalRep R.O (R.cofree V) :=
  R.translate.tensor (RationalRep.trivial _ _)

def constantCoefficients : V →ₗ[ℂ] R.cofree V := TensorProduct.mk ℂ _ _ 1

variable {V}

def cofreeComplex (D : Complex ℂ V) : Complex ℂ (R.cofree V) := tensorCx R.coordDG.toComplex D

@[simp] theorem closeCofree_read (x : N) (v : V) :
    evalTensor x (R.constantCoefficients V v) = v := by
  change evalTensor x (1 ⊗ₜ[ℂ] v) = _
  simp

theorem cofree_tmul (x : N) (f : R.O) (v : V) :
    R.cofreeAct V x (f ⊗ₜ[ℂ] v) = R.translate x f ⊗ₜ[ℂ] v := rfl

@[simp] theorem cofree_read (x y : N) (t : R.cofree V) :
    evalTensor y (R.cofreeAct V x t) = evalTensor (y*x) t := by
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul => simp [cofree_tmul, translate, RegularGroup.right, RationalRep.pull]; rfl

theorem closeCofree_fixed (v : V) : R.constantCoefficients V v ∈ (R.cofreeAct V).invariants :=
  fun _ => evalTensor_ext fun _ => by simp

theorem cofree_compatible (D : Complex ℂ V) :
    R.CompatibleAction (R.cofreeComplex D) (R.cofreeAct V) :=
  R.translation.compatibleAction.tensor (CompatibleAction.trivial R D)

theorem cofreeComplex_levels (D : Complex ℂ V) :
    (R.cofreeComplex D).toGrading = tensorL R.levels D.toGrading := rfl

theorem cofreeComplex_d (D : Complex ℂ V) (f : R.O) (v : V) :
    (R.cofreeComplex D).d (f ⊗ₜ[ℂ] v) = f ⊗ₜ[ℂ] D.d v := by
  rw [cofreeComplex, tensor_d, show R.coordDG.toGrading = R.levels from rfl, flip,
    show R.coordDG.d f = 0 from rfl, TensorProduct.zero_tmul, zero_add]

theorem cofreeComplex_d_read (D : Complex ℂ V) (x : N) (t : R.cofree V) :
    evalTensor x ((R.cofreeComplex D).d t) = D.d (evalTensor x t) := by
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul => simp [cofreeComplex_d]

theorem cofreeComplex_scale (D : Complex ℂ V) (z : GradingTorus) (x : N) (t : R.cofree V) :
    evalTensor x (scale (R.cofreeComplex D).toGrading z t) =
      scale D.toGrading z (evalTensor (R.ν z x) t) := by
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul => simp [cofreeComplex_levels,scale_tmul]

variable (p : Prop)

abbrev cofreeForms (D : Complex ℂ V) : Complex ℂ (R.Form p ⊗[ℂ] R.cofree V) :=
  (R.twistingCochain_tau p).cx (D := R.cofreeComplex D) (ρ := R.cofreeAct V) (R.cofree_compatible D)

theorem assoc_cofreeForms (D : Complex ℂ V) :
    QuasiIso (tensorCx (R.regularForms p) D) (R.cofreeForms p D)
      (TensorProduct.assoc ℂ _ _ _).toLinearMap := by
  refine quasiIso_assoc (L := R.formGrading p) (M := R.levels) (T := D.toGrading) rfl rfl ?_
  intro a f v
  obtain ⟨_, _, c, e, h⟩ := R.translate.orbitExpansion f
  have ht : (R.cofreeAct V).OrbitExpansion (f ⊗ₜ[ℂ] v) c (fun i => e i ⊗ₜ[ℂ] v) := by
    intro x
    simp [cofree_tmul, h _, TensorProduct.sum_tmul, TensorProduct.smul_tmul]
  rw [tensor_d,
    show (R.regularForms p).toGrading = tensorL (R.form p).toGrading R.levels from rfl,
    tensor_flip, flip, regularForms, cofreeForms,
    (R.twistingCochain_tau p).d_tmul R.translation.compatibleAction a h,
    (R.twistingCochain_tau p).d_tmul (R.cofree_compatible D) a ht, cofreeComplex_d,
    show R.coordDG.d f = 0 from rfl]
  simp [TensorProduct.add_tmul, TensorProduct.sum_tmul]
  abel

theorem quasiIso_cofreeForms (sp : QuasiIso scalarDG.toComplex (R.regularForms p)
      (R.constantForms p))
    (D : Complex ℂ V) :
    QuasiIso D (R.cofreeForms p D)
      (TensorProduct.mk ℂ _ _ 1 ∘ₗ R.constantCoefficients V) := by
  refine ((R.assoc_cofreeForms p D).comp ((sp.tensor (QuasiIso.id D)).comp
    (quasiIso_unit D))).congr (fun v => ?_)
  change TensorProduct.assoc ℂ _ _ _ (R.constantForms p 1 ⊗ₜ[ℂ] v) = _
  rw [constantForms_apply, one_smul, TensorProduct.assoc_tmul]
  rfl

end DilationGroup

variable {X : Type} {A : CoordinateRing X}

/-- Evaluate in the middle of a triple tensor. -/
def evalMiddle (x : X) : U ⊗[ℂ] (A ⊗[ℂ] V) →ₗ[ℂ] U ⊗[ℂ] V :=
  (evalTensor x).lTensor _

theorem evalMiddle_tmul (x : X) (u : U) (t : A ⊗[ℂ] V) :
    evalMiddle x (u ⊗ₜ[ℂ] t) = u ⊗ₜ[ℂ] evalTensor x t := rfl

theorem evalMiddle_eq (x : X) (t : U ⊗[ℂ] (A ⊗[ℂ] V)) :
    evalMiddle x t = evalTensor x (TensorProduct.leftComm ℂ _ _ _ t) := by
  induction t with
  | add => simp only [map_add, *]
  | tmul u t =>
    induction t with
    | add => simp only [TensorProduct.tmul_add,map_add, *]
    | tmul => simp [evalMiddle_tmul]

theorem evalMiddle_ext {s t : U ⊗[ℂ] (A ⊗[ℂ] V)}
    (h : ∀ x, evalMiddle x s = evalMiddle x t) : s = t := by
  simp only [evalMiddle_eq] at h
  exact (TensorProduct.leftComm ℂ U A V).injective (evalTensor_ext h)

theorem evalMiddle_poly (t : U ⊗[ℂ] (A ⊗[ℂ] V)) : IsPolynomial A (fun x => evalMiddle x t) := by
  simp only [evalMiddle_eq]
  exact poly_readAt _

theorem evalMiddle_exists {τ : X → U ⊗[ℂ] V} (h : IsPolynomial A τ) :
    ∃ t : U ⊗[ℂ] (A ⊗[ℂ] V), ∀ x, evalMiddle x t = τ x :=
  ⟨(TensorProduct.leftComm ℂ U A V).symm (tensorOfFun A τ),
    fun x => by rw [evalMiddle_eq,LinearEquiv.apply_symm_apply,h.evalTensor_tensorOfFun]⟩

namespace DilationGroup.DilationMap
variable {p : N →* P}
    (a : R.DilationMap S p)

def cofreePull (V : Type) [AddCommGroup V] [Module ℂ V] (a : R.DilationMap S p) :
    S.cofree V →ₗ[ℂ] R.cofree V :=
  a.reg.pull.toLinearMap.rTensor V

@[simp] theorem read_cofreePull (x : N) (t : S.cofree V) :
    evalTensor x (a.cofreePull V t) = evalTensor (p x) t := by
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul => simp [cofreePull]

theorem cofreePull_act (x : N) (t : S.cofree V) :
    a.cofreePull V (S.cofreeAct V (p x) t) = R.cofreeAct V x (a.cofreePull V t) :=
  evalTensor_ext fun _ => by simp

theorem cofreePull_chainCompatible (D : Complex ℂ V) :
    ChainCompatible (S.cofreeComplex D) (R.cofreeComplex D) (a.cofreePull V) :=
  ⟨graded_iff.mpr fun _ _ => evalTensor_ext fun _ => by simp [cofreeComplex_scale,a.ν],
    fun _ => evalTensor_ext fun _ => by simp [cofreeComplex_d_read]⟩

end DilationGroup.DilationMap
namespace SemidirectProduct

variable (B : SemidirectProduct S R O)

def rest (x : P) : N := (B.tail x⁻¹)⁻¹

theorem reg_rest : IsRegular S.O R.O B.rest :=
  R.regular.reg_inv.comp (B.reg_tail.comp S.regular.reg_inv)

theorem inc_rest (x : P) : B.inc (B.rest x) = x * B.con (B.base x)⁻¹ := by
  simp [rest, inc_tail]

@[simp] theorem rest_inc (y : N) : B.rest (B.inc y) = y := B.inc_inj (by simp [inc_rest])

@[simp] theorem rest_mul_con (x : P) (g : G) : B.rest (x * B.con g) = B.rest x :=
  B.inc_inj (by simp [inc_rest, mul_assoc])

variable (V)

def filterCofree : B.sections (S.cofreeAct V) →ₗ[ℂ] R.Form True ⊗[ℂ] R.cofree V :=
  (B.arrow.cofreePull V).lTensor _ ∘ₗ Submodule.subtype _

private def formAction : RationalRep O (R.Form True ⊗[ℂ] V) :=
  (B.reductiveAction.forms True).tensor (RationalRep.trivial _ _)

variable {V}

theorem evalMiddle_filterCofree (t : B.sections (S.cofreeAct V)) (x : N) :
    evalMiddle x (B.filterCofree V t) = evalMiddle (B.inc x) t.val := by
  change evalMiddle x ((B.arrow.cofreePull V).lTensor _ t.val) = _
  induction t.val with
  | add => simp only [map_add, *]
  | tmul => simp [evalMiddle_tmul]

private theorem evalMiddle_diagonalAction
    (t : R.Form True ⊗[ℂ] S.cofree V) (g : G) (x : P) :
    evalMiddle x (B.diagonalAction (S.cofreeAct V) g t) =
      B.formAction V g (evalMiddle (x * B.con g) t) := by
  induction t with
  | add => simp only [map_add, *]
  | tmul => simp [evalMiddle_tmul, formAction, RationalRep.trivial]

private theorem reconstruct (t : B.sections (S.cofreeAct V)) (x : P) :
    evalMiddle x t.val =
      B.formAction V (B.base x)⁻¹ (evalMiddle (B.rest x) (B.filterCofree V t)) := by
  rw [evalMiddle_filterCofree, inc_rest, ← evalMiddle_diagonalAction, t.property]

theorem filter_bij : Function.Bijective (B.filterCofree V) := by
  refine ⟨fun s t e => Subtype.ext (evalMiddle_ext fun x => by
    rw [B.reconstruct s, B.reconstruct t, e]), fun t => ?_⟩
  have h : IsPolynomial S.O (fun x =>
      B.formAction V (B.base x)⁻¹ (evalMiddle (B.rest x) t)) :=
    ((evalMiddle_poly t).comp B.reg_rest).app
      (fun u => ((B.formAction V).poly u).comp (B.reductive.reg_inv.comp B.reg_base))
  obtain ⟨s, hs⟩ := evalMiddle_exists h
  have hm : s ∈ B.sections (S.cofreeAct V) :=
    fun g => evalMiddle_ext fun x => by
      rw [evalMiddle_diagonalAction, hs, hs, ← RationalRep.mul]
      simp
  exact ⟨⟨s, hm⟩, evalMiddle_ext fun x => by simp [evalMiddle_filterCofree, hs]⟩

theorem filter_quasiIso (D : Complex ℂ V) :
    QuasiIso (B.ce (S.cofree_compatible D)) (R.cofreeForms True D) (B.filterCofree V) :=
  QuasiIso.bij
    (((R.twistingCochain_tau True).chainCompatible_coeff (B.compatibleAction
            (S.cofree_compatible D)) (R.cofree_compatible D)
      (B.arrow.cofreePull_chainCompatible D) B.arrow.cofreePull_act).comp (B.into _)) B.filter_bij

variable (V)

def commutativeCoefficientsCofree : V →ₗ[ℂ] B.sections (S.cofreeAct V) :=
  (TensorProduct.mk ℂ _ _ 1 ∘ₗ S.constantCoefficients V).codRestrict _ fun v g => by
    change B.diagonalAction (S.cofreeAct V) g (1 ⊗ₜ[ℂ] S.constantCoefficients V v) = _
    rw [diagonalAction_tmul, S.closeCofree_fixed v,
        (B.reductiveAction.equivariantDGA True).acts.one]
    rfl

variable {V}

theorem filter_commutativeCoefficients (v : V) :
    B.filterCofree V (B.commutativeCoefficientsCofree V v) = 1 ⊗ₜ[ℂ] R.constantCoefficients V v :=
  evalMiddle_ext fun x => by
    rw [evalMiddle_filterCofree]
    change evalMiddle (B.inc x) (1 ⊗ₜ[ℂ] S.constantCoefficients V v) = _
    simp [evalMiddle_tmul]

theorem commutativeCoefficients_quasiIso (D : Complex ℂ V) :
    QuasiIso D (B.ce (S.cofree_compatible D)) (B.commutativeCoefficientsCofree V) := by
  have g := B.filter_quasiIso D
  have h :
      QuasiIso D (R.cofreeForms True D) (B.filterCofree V ∘ₗ B.commutativeCoefficientsCofree V) :=
    (R.quasiIso_cofreeForms True (R.deRhamAlgebra_quasiIso B.positive) D).congr
      (fun v => (B.filter_commutativeCoefficients v).symm)
  exact g.post (g.chainCompatible.cancel_left B.filter_bij.1 h.chainCompatible) h

end SemidirectProduct

end

end OAI.RepresentationTheory.Graded
