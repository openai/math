import OAI.RepresentationTheory.Graded.BimoduleRestriction
import OAI.RepresentationTheory.Graded.ChargeCohomology

/-!
Induced actions on forms and cofree resolutions of systems over disjoint sets of slots.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

set_option genInjectivity false

namespace CofreeForms

open scoped Classical TensorProduct
open OAI.Algebra.BigradedComplex Algebraic

variable {U V W : Type}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]

@[reducible] local instance tensorAddCommGroup {X : Type} (A : CoordinateRing X) :
    AddCommGroup (A ⊗[ℂ] V) := inferInstance

section Charts
variable {X Y : Type} {A : CoordinateRing X} {B : CoordinateRing Y}

/-- `U` identified with regular maps from X to V. -/
structure EvaluationModel (A : CoordinateRing X) (e : X → U →ₗ[ℂ] V) : Prop where
  detect : ∀ {u v : U}, (∀ x, e x u = e x v) → u = v
  lift {F : X → V} : IsPolynomial A F → ∃ u, ∀ x, e x u = F x
  poly (u : U) : IsPolynomial A (fun x => e x u)

namespace EvaluationModel

variable {e : X → U →ₗ[ℂ] V} (H : EvaluationModel A e)

theorem read (A : CoordinateRing X) :
    EvaluationModel A (evalTensor : X → A ⊗[ℂ] V →ₗ[ℂ] V) :=
  ⟨fun h => evalTensor_ext h,
   fun h => ⟨_, h.evalTensor_tensorOfFun⟩, poly_readAt⟩

include H

theorem congr {e' : X → U →ₗ[ℂ] V} (h : ∀ x u, e x u = e' x u) :
    EvaluationModel A e' := by
  rwa [← funext (show ∀ x, e x = e' x from fun _ => LinearMap.ext (h _))]

theorem source (l : W →ₗ[ℂ] U) (h : Function.Bijective l) :
    EvaluationModel A (fun x => e x ∘ₗ l) where
  detect t := h.1 (H.detect t)
  poly w := H.poly (l w)
  lift hF := by
    obtain ⟨u, tu⟩ := H.lift hF
    obtain ⟨w, rfl⟩ := h.2 u
    exact ⟨w, tu⟩

theorem pull (f : Y → X) (g : X → Y) (hf : IsRegular B A f) (hg : IsRegular A B g)
    (fg : ∀ x, f (g x) = x) (gf : ∀ y, g (f y) = y) :
    EvaluationModel B (fun y => e (f y)) where
  detect t := H.detect fun x => by rw [← fg x]; exact t _
  poly u := (H.poly u).comp hf
  lift hF := by
    obtain ⟨u, tu⟩ := H.lift (hF.comp hg)
    exact ⟨u, fun y => by rw [tu, gf]⟩

private theorem extension :
    ∃ l : (X → V) →ₗ[ℂ] U, ∀ {F}, IsPolynomial A F → ∀ x, e x (l F) = F x := by
  obtain ⟨l, tl⟩ := retract_inj (LinearMap.pi e)
    (fun _ _ h => H.detect (congrFun h))
  refine ⟨l, fun {F} h x => ?_⟩
  obtain ⟨u, tu⟩ := H.lift h
  have eq : LinearMap.pi e u = F := funext tu
  rw [← eq, tl]
  rfl

theorem comp {b : Y → V →ₗ[ℂ] W} (K : EvaluationModel B b) :
    EvaluationModel (A.prod B) (fun p => b p.2 ∘ₗ e p.1) where
  detect t := H.detect fun x => K.detect fun y => t (x, y)
  poly u := ((H.poly u).map (LinearMap.pi b)).uncurry fun x => K.poly (e x u)
  lift {F} hF := by
    obtain ⟨l, tl⟩ := K.extension
    obtain ⟨u, tu⟩ := H.lift (hF.curry.map l)
    refine ⟨u, ?_⟩
    rintro ⟨x, y⟩
    have p : IsPolynomial B (fun y => F (x, y)) :=
      hF.comp ((IsRegular.const x).pair IsRegular.id)
    change b y (e x u) = _
    rw [tu]
    exact tl p y

theorem identify {b : X → W →ₗ[ℂ] V} (K : EvaluationModel A b) :
    ∃ i : U ≃ₗ[ℂ] W, ∀ x u, b x (i u) = e x u := by
  obtain ⟨l, tl⟩ := K.extension
  let f := l ∘ₗ LinearMap.pi e
  have tf (x : X) (u : U) : b x (f u) = e x u := tl (H.poly u) x
  refine ⟨LinearEquiv.ofBijective f ⟨?_, ?_⟩, tf⟩
  · exact fun _ _ h => H.detect fun _ => by rw [← tf, h, tf]
  · intro w
    obtain ⟨u, tu⟩ := H.lift (K.poly w)
    exact ⟨_, K.detect fun x => (tf x u).trans (tu x)⟩

end EvaluationModel
end Charts

open CurrentAlgebra

variable {N : Type} [Group N] (R : DilationGroup N)

/-- Evaluation in the regular coefficient variable. -/
def evaluateKernel (n : N) : R.RegularForms True →ₗ[ℂ] R.Form True :=
  evalTensor n ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap

theorem tmul_evaluateKernel (n : N) (a : R.Form True) (f : R.O) :
    evaluateKernel R n (a ⊗ₜ[ℂ] f) = ev n f • a := rfl

theorem evaluationModel_evaluateKernel : EvaluationModel R.O (evaluateKernel R) :=
  (EvaluationModel.read (V := R.Form True) R.O).source (TensorProduct.comm ℂ
      (R.Form True) R.O).toLinearMap
    (TensorProduct.comm ℂ _ _).bijective

theorem evaluateKernel_scale (z : GradingTorus) (n : N) (t : R.RegularForms True) :
    evaluateKernel R n (scale (R.regularForms True).toGrading z t) =
      scale (R.formGrading True) z (evaluateKernel R (R.ν z n) t) := by
  rw [show (R.regularForms True).toGrading = tensorL (R.formGrading True) R.levels from rfl]
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul => simp only [scale_tmul, tmul_evaluateKernel, DilationGroup.ev_scale, map_smul]

/-- Left translation in the coefficient variable. -/
private def translateForms (n : N) : R.RegularForms True →ₗ[ℂ] (R.O ⊗[ℂ] R.Form True) :=
  (leftTrans R n).toLinearMap.rTensor _ ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap

private theorem tmul_translateForms (n : N) (a : R.Form True) (f : R.O) :
    translateForms R n (a ⊗ₜ[ℂ] f) = leftTrans R n f ⊗ₜ[ℂ] a := rfl

private theorem read_translateForms (n m : N) (t : R.RegularForms True) :
    evalTensor m (translateForms R n t) = evaluateKernel R (n * m) t := by
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]
  | tmul => rfl

private def wedgeAction : R.O ⊗[ℂ] R.Form True →ₗ[ℂ] R.Form True :=
  TensorProduct.lift (LinearMap.mul ℂ _ ∘ₗ R.tau True)

private theorem tmul_wedgeAction (f : R.O) (a : R.Form True) :
    wedgeAction R (f ⊗ₜ[ℂ] a) = R.tau True f * a := rfl

private theorem evaluateKernel_derivative (n : N) (t : R.RegularForms True) :
    evaluateKernel R n ((R.regularForms True).d t) =
      (R.form True).d (evaluateKernel R n t) + wedgeAction R (translateForms R n t) := by
  induction t using TensorProduct.inductionOn with
  | add => simp only [map_add, *]; abel
  | tmul a f =>
    obtain ⟨ι, _, c, e, h⟩ := R.regular.coproductExpansion f
    rw [DilationGroup.regularForms, (R.twistingCochain_tau True).d_tmul
        R.translation.compatibleAction a (h.right_orbitExpansion R.regular),
      show R.coordDG.d f = 0 from rfl, TensorProduct.tmul_zero, add_zero,
      tmul_translateForms, tmul_wedgeAction, cop_left h]
    simp only [map_add, map_sum, tmul_evaluateKernel, map_smul,
      Finset.sum_mul, smul_mul_assoc, R.tau_signElement True trivial]
    rfl

theorem d_evaluateKernel (n : N) (t : R.RegularForms True)
    {ι : Type} [Fintype ι] {c : ι → R.O} {a : ι → R.Form True}
    (row : ∀ m, evaluateKernel R (n*m) t = ∑ i, ev m (c i) • a i) :
    evaluateKernel R n ((R.regularForms True).d t) =
      (R.form True).d (evaluateKernel R n t) + ∑ i, R.tau True (c i) * a i := by
  have e : translateForms R n t = ∑ i, c i ⊗ₜ[ℂ] a i := evalTensor_ext fun m => by
    rw [read_translateForms, row, map_sum]
    simp only [evalTensor_tmul]
  rw [evaluateKernel_derivative, e, map_sum]
  simp only [tmul_wedgeAction]

theorem tau_anti (f : R.O) :
    R.tau True (antipode R f) = -R.tau True f := by
  obtain ⟨ι, _, c, d, h⟩ := R.regular.coproductExpansion f
  have e : ∑ i, antipode R (c i) * d i = ev 1 f • 1 := ev_ext fun x => by
    simpa [ev_antipode] using (h x⁻¹ x).symm
  have t := congrArg (R.tau True) e
  simp only [map_sum, R.tau_mul True trivial, ev_antipode, inv_one, Finset.sum_add_distrib,
    map_smul, DilationGroup.tau_one, smul_zero] at t
  suffices R.tau True f + R.tau True (antipode R f) = 0 from eq_neg_of_add_eq_zero_right this
  conv =>
    lhs
    left
    rw [← h.counit_l]
  conv =>
    lhs
    right
    rw [← h.counit_r]
  simp only [map_sum, map_smul]
  exact t

theorem d_evaluateKernel_inv (n : N) (t : R.RegularForms True)
    {ι : Type} [Fintype ι] {c : ι → R.O} {a : ι → R.Form True}
    (row : ∀ m, evaluateKernel R (n*m) t = ∑ i, ev m⁻¹ (c i) • a i) :
    evaluateKernel R n ((R.regularForms True).d t) =
      (R.form True).d (evaluateKernel R n t) - ∑ i, R.tau True (c i) * a i := by
  rw [d_evaluateKernel R n t (c := fun i => antipode R (c i)) (a := a) row]
  simp only [tau_anti, neg_mul, Finset.sum_neg_distrib, sub_eq_add_neg]

variable {P : Type} [Group P] (S : DilationGroup P)

abbrev InducedForms := S.cofree (R.RegularForms True)

abbrev inducedForms := S.cofreeComplex (R.regularForms True)

@[reducible] local instance addInducedForms : AddCommGroup (InducedForms R S) := inferInstance
@[reducible] local instance modInducedForms : Module ℂ (InducedForms R S) := inferInstance

def wideSubcategory (q : P × N) : InducedForms R S →ₗ[ℂ] R.Form True :=
  evaluateKernel R q.2 ∘ₗ evalTensor q.1

theorem evaluationModel_wideSubcategory : EvaluationModel (S.O.prod R.O) (wideSubcategory R S) :=
  (EvaluationModel.read S.O).comp (evaluationModel_evaluateKernel R)

theorem wideSubcategory_scale (z : GradingTorus) (p : P) (n : N) (t : InducedForms R S) :
    wideSubcategory R S (p, n) (scale (inducedForms R S).toGrading z t) =
      scale (R.formGrading True) z (wideSubcategory R S (S.ν z p, R.ν z n) t) := by
  simp only [wideSubcategory, LinearMap.comp_apply, inducedForms, DilationGroup.cofreeComplex_scale,
      evaluateKernel_scale]

theorem d_wideSubcategory (p : P) (n : N) (t : InducedForms R S)
    {ι : Type} [Fintype ι] {c : ι → R.O} {a : ι → R.Form True}
    (row : ∀ m, wideSubcategory R S (p, n*m) t = ∑ i, ev m⁻¹ (c i) • a i) :
    wideSubcategory R S (p, n) ((inducedForms R S).d t) =
      (R.form True).d (wideSubcategory R S (p, n) t) - ∑ i, R.tau True (c i) * a i := by
  simp only [wideSubcategory, LinearMap.comp_apply, inducedForms,
      DilationGroup.cofreeComplex_d_read]
  exact d_evaluateKernel_inv R n (evalTensor p t) row

private def constant :=
  (TensorProduct.rid ℂ S.O).symm.toLinearMap

private theorem cross_constant :
    QuasiIso S.coordDG.toComplex (S.cofreeComplex scalarDG.toComplex) (constant S) := by
  refine QuasiIso.bij ⟨?_, ?_⟩ (TensorProduct.rid ℂ S.O).symm.bijective
  · intro i f hf
    rw [← add_zero i]
    exact degree_tmul hf (scalarDG_degree 1)
  · intro f
    rw [show S.coordDG.d f = 0 from rfl, map_zero,
      show constant S f = f ⊗ₜ[ℂ] (1 : ℂ) from rfl,
      DilationGroup.cofreeComplex_d, scalarDG_d, TensorProduct.tmul_zero]

def liftConstants : S.O →ₗ[ℂ] InducedForms R S :=
  TensorProduct.map LinearMap.id (R.constantForms True) ∘ₗ constant S

theorem cross_liftConstants (h : R.Positive) :
    QuasiIso S.coordDG.toComplex (inducedForms R S) (liftConstants R S) :=
  ((QuasiIso.id _).tensor (R.deRhamAlgebra_quasiIso h)).comp (cross_constant S)

theorem wideSubcategory_liftConstants (f : S.O) (p : P) (n : N) :
    wideSubcategory R S (p, n) (liftConstants R S f) = ev p f • 1 := by
  change evaluateKernel R n (evalTensor p (f ⊗ₜ[ℂ] R.constantForms True 1)) = _
  rw [evalTensor_tmul, map_smul, DilationGroup.constantForms_apply, one_smul,
    tmul_evaluateKernel, map_one, one_smul]

end CofreeForms

namespace CofreeForms

open scoped Classical TensorProduct
open OAI.Algebra.BigradedComplex Algebraic

attribute [local instance] addInducedForms modInducedForms

variable {P N G : Type} [Group P] [Group N] [Group G]
    {R : DilationGroup N} {S : DilationGroup P} {O : CoordinateRing G}
    {U : Type} [AddCommGroup U] [Module ℂ U]

theorem boundedBelow (h : R.Positive) (S : DilationGroup P) :
    BoundedBelow (inducedForms R S) 0 := by
  have t : BoundedBelow R.coordDG.toComplex 0 :=
    R.within.mono (by rintro _ ⟨_, rfl⟩; simp)
  exact S.cofreeComplex_boundedBelow (DilationGroup.twistingCochain_boundedBelow h True
      R.translation.compatibleAction t)

variable (B : SemidirectProduct S R O) (C : Complex ℂ U)
    (ρ : RationalRep (S.O.prod S.O) U) (η : U →ₗ[ℂ] R.Form True)

/-- Cross-section for the coordinates. -/
def relativePair (p : P) (n : N) : P × P :=
  (B.inc (n⁻¹), B.inc (n⁻¹) * p)

def evaluateAction (q : P × N) :=
  η ∘ₗ ρ (relativePair B q.1 q.2)

structure Realization : Prop where
  compatibleAction : (S.prod S).CompatibleAction C ρ
  grade : Graded.PreservesDegree C.toGrading (R.formGrading True) η
  evaluationModel : EvaluationModel (S.O.prod R.O) (evaluateAction B ρ η)
  d (u : U) : ∃ (ι : Type) (_ : Fintype ι)
    (c : ι → R.O) (a : ι → R.Form True),
    (∀ m, η (ρ (B.inc m, B.inc m) u) = ∑ i, ev m (c i) • a i) ∧
    (R.form True).d (η u) = η (C.d u) + ∑ i, R.tau True (c i) * a i
  diagonal (g : G) (z : ℂ) (u : U) (h : η u = z • 1) :
    η (ρ (B.con g, B.con g) u) = z • 1

theorem relativePair_ν (z : GradingTorus) (p : P) (n : N) :
    (S.prod S).ν z (relativePair B p n) = relativePair B (S.ν z p) (R.ν z n) := by
  have h : S.ν z (B.inc (n⁻¹)) = B.inc ((R.ν z n)⁻¹) := by
    rw [← B.arrow.ν, map_inv (R.ν z)]
  exact Prod.ext h ((map_mul (S.ν z) _ _).trans (congrArg (· * S.ν z p) h))

theorem relativePair_mul (p : P) (n m : N) :
    relativePair B p (n*m) = (B.inc m⁻¹, B.inc m⁻¹) * relativePair B p n := by
  simp [relativePair, mul_assoc]

theorem relativePair_cover (x y : P) :
    ∃ (g : G) (n : N),
      (x, y) = (B.con g, B.con g) * relativePair B (x⁻¹ * y) n := by
  refine ⟨B.base x, (B.tail x)⁻¹, Prod.ext ?_ ?_⟩
  · simp [relativePair]
  · simp [relativePair, ← mul_assoc]

namespace Realization

variable {B C ρ η} (H : Realization B C ρ η)

def identify : U ≃ₗ[ℂ] InducedForms R S :=
  (H.evaluationModel.identify (evaluationModel_wideSubcategory _ _)).choose

theorem wideSubcategory_identify (p : P) (n : N) (u : U) :
    wideSubcategory R S (p, n) (H.identify u) = η (ρ (relativePair B p n) u) :=
  (H.evaluationModel.identify (evaluationModel_wideSubcategory _ _)).choose_spec (p, n) u

theorem grade_identify :
    Graded.PreservesDegree C.toGrading (inducedForms R S).toGrading H.identify.toLinearMap := by
  refine graded_iff.mpr fun z u => (evaluationModel_wideSubcategory R S).detect ?_
  rintro ⟨p, n⟩
  simp only [LinearEquiv.coe_coe]
  rw [wideSubcategory_scale, wideSubcategory_identify, wideSubcategory_identify,
    ← relativePair_ν, ← H.grade.scale]
  exact congrArg η (H.compatibleAction.compat z (relativePair B p n) u).symm

/-- The identification is a chain map. -/
theorem chainCompatible : ChainCompatible C (inducedForms R S) H.identify.toLinearMap := by
  refine ⟨H.grade_identify, fun u => (evaluationModel_wideSubcategory R S).detect ?_⟩
  rintro ⟨p, n⟩
  simp only [LinearEquiv.coe_coe]
  obtain ⟨ι, _, c, a, row, d⟩ := H.d (ρ (relativePair B p n) u)
  have row' (m) : wideSubcategory R S (p, n*m) (H.identify u) = ∑ i, ev m⁻¹ (c i) • a i := by
    rw [wideSubcategory_identify, relativePair_mul, ρ.mul]
    exact row m⁻¹
  rw [d_wideSubcategory R S p n _ row', wideSubcategory_identify, wideSubcategory_identify, d,
      add_sub_cancel_right]
  exact congrArg η (H.compatibleAction.d (relativePair B p n) u).symm

include H in
theorem boundedBelow : BoundedBelow C 0 :=
  (CofreeForms.boundedBelow B.positive S).preimage H.grade_identify H.identify.injective

def includeConstants : S.O →ₗ[ℂ] U :=
  H.identify.symm.toLinearMap ∘ₗ liftConstants R S

theorem quasiIso :
    QuasiIso S.coordDG.toComplex C H.includeConstants :=
  (QuasiIso.bij H.chainCompatible.symm H.identify.symm.bijective).comp
    (cross_liftConstants _ _ B.positive)

theorem code (v : P × P) (f : S.O) :
    η (ρ v (H.includeConstants f)) = ev (v.1⁻¹ * v.2) f • 1 := by
  rcases v with ⟨x, y⟩
  obtain ⟨g, n, h⟩ := relativePair_cover B x y
  change η (ρ (x, y) _) = ev (x⁻¹ * y) f • 1
  rw [h, ρ.mul]
  apply H.diagonal
  rw [← H.wideSubcategory_identify, includeConstants, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply, wideSubcategory_liftConstants]

theorem center (f : S.O) :
    η (H.includeConstants f) = ev 1 f • 1 := by simpa using H.code 1 f

include H in
theorem detect {u u' : U} (e : ∀ v, η (ρ v u) = η (ρ v u')) :
    u = u' :=
  H.evaluationModel.detect fun _ => e _

theorem equivariant :
    S.regular.twoSided.Intertwines ρ H.includeConstants := by
  intro w f
  refine H.detect fun v => ?_
  rw [← ρ.mul, H.code, H.code, RegularGroup.ev_twoSided]
  simp [mul_assoc]

end Realization
end CofreeForms

open scoped Classical TensorProduct
open OAI.Algebra.BigradedComplex Algebraic

variable {P N G : Type} [Group P] [Group N] [Group G]
    {R : DilationGroup N} {S : DilationGroup P} {O : CoordinateRing G}
    {B : SemidirectProduct S R O}

namespace CofreeForms

variable {U V : Type}
    [AddCommGroup U] [Module ℂ U]
    [AddCommGroup V] [Module ℂ V]

theorem evaluationModel_coact (ρ : RationalRep O U) {l : U →ₗ[ℂ] V}
    (h : Function.Bijective (l.lTensor _ ∘ₗ ρ.coact)) :
    EvaluationModel O (fun g => l ∘ₗ ρ g) :=
  ((EvaluationModel.read O).source _ h).congr fun g u => by
    have aux (t : O ⊗[ℂ] U) : evalTensor g (l.lTensor _ t) = l (evalTensor g t) := by
      induction t with
      | add => simp only [map_add, *]
      | tmul => simp
    simp only [LinearMap.comp_apply, aux, RationalRep.evalTensor_coact]

theorem evaluationModel_inducedAction {κ : RationalRep (O.prod O) U} {τ : RationalRep O V}
    {e : U →ₗ[ℂ] V}
    (h : InducedAction κ τ e) :
    EvaluationModel O (fun g => e ∘ₗ κ (1, g)) where
  detect := h.ext
  lift t := h.lift _ t
  poly u := ((κ.poly u).comp ((IsRegular.const 1).pair IsRegular.id)).map e

theorem boundedBelow_inducedAction {κ : RationalRep (O.prod O) U} {τ : RationalRep O V}
    {e : U →ₗ[ℂ] V}
    {C : Complex ℂ U} {D : Complex ℂ V} (h : InducedAction κ τ e)
    (p : EquivariantComplex C κ) (j : ChainCompatible C D e) {k} (f : BoundedBelow D k) :
    BoundedBelow C k := by
  intro i u hu nz
  by_contra b
  refine nz (h.detect _ fun g => ?_)
  by_contra ne
  exact b (f (j.grade ((p _).grade hu)) ne)

theorem form_boundedBelow (pos : R.Positive) : BoundedBelow (R.form True).toComplex 0 :=
  (CurrentAlgebra.positive_component pos True).mono (by
    rintro _ ⟨d, n, rfl, _⟩
    rw [CurrentAlgebra.δ_bidegree]
    exact Int.natCast_nonneg d)

section Change
variable (B)

private def inverseCoordinates (q : P × N) : (N × N) × G :=
  let s := relativePair B q.1 q.2
  ((q.2⁻¹, B.tail s.2), B.base s.2)

private def normal (q : (N × N) × G) : P × N :=
  ((B.inc q.1.1)⁻¹ * (B.con q.2 * B.inc q.1.2), q.1.1⁻¹)

private theorem change_evaluationModel {e : (N × N) × G → U →ₗ[ℂ] V}
    (h : EvaluationModel ((R.O.prod R.O).prod O) e) :
    EvaluationModel (S.O.prod R.O) (fun q => e (inverseCoordinates B q)) := by
  refine h.pull _ (normal B) ?_ ?_ ?_ ?_
  · have t : IsRegular (S.O.prod R.O) S.O (fun q => (relativePair B q.1 q.2).2) :=
      S.regular.reg_mul.comp
        ((B.arrow.reg.comp (R.regular.reg_inv.comp IsRegular.snd)).pair IsRegular.fst)
    exact ((R.regular.reg_inv.comp IsRegular.snd).pair (B.reg_tail.comp t)).pair
      (B.reg_base.comp t)
  · exact (S.regular.reg_mul.comp
      ((S.regular.reg_inv.comp (B.arrow.reg.comp (IsRegular.fst.comp IsRegular.fst))).pair
        (S.regular.reg_mul.comp
          ((B.reg_con.comp IsRegular.snd).pair (B.arrow.reg.comp (IsRegular.snd.comp IsRegular.fst))))))
          |>.pair (R.regular.reg_inv.comp (IsRegular.fst.comp IsRegular.fst))
  · rintro ⟨⟨x, y⟩, g⟩
    simp [inverseCoordinates, normal, relativePair]
  · rintro ⟨p, n⟩
    simp only [normal, inverseCoordinates, relativePair, SemidirectProduct.combine,
        inv_mul_cancel_left, inv_inv]

end Change

variable (B)
    {C : Complex ℂ U} {D : Complex ℂ V}
    {ρ : RationalRep (S.O.prod S.O) U}
    {κ : RationalRep (O.prod O) V}
    {τ : RationalRep O (R.Form True)}
    {l : U →ₗ[ℂ] V} {e : V →ₗ[ℂ] R.Form True}

theorem full
    (rich : Function.Bijective (l.lTensor _ ∘ₗ ((B.prod B).onN ρ).coact))
    (h : InducedAction κ τ e)
    (equi : ((B.prod B).onG ρ).Intertwines κ l) :
    EvaluationModel (S.O.prod R.O) (evaluateAction B ρ (e ∘ₗ l)) := by
  refine (change_evaluationModel B
    ((evaluationModel_coact _ rich).comp (evaluationModel_inducedAction h))).congr ?_
  rintro ⟨p, n⟩ u
  let q := inverseCoordinates B (p, n)
  change e (κ (1, q.2) (l (ρ (B.inc q.1.1, B.inc q.1.2) u))) =
    e (l (ρ (relativePair B p n) u))
  rw [← equi]
  change e (l (ρ (B.con 1, B.con q.2) _)) = _
  have eq : (B.con 1, B.con q.2) * (B.inc q.1.1, B.inc q.1.2) = relativePair B p n :=
    Prod.ext (by simp [q, inverseCoordinates, relativePair]) (B.combine _)
  rw [← ρ.mul, eq]

theorem point
    {s : DgAction ((R.prod R).form True) D}
    (fit : (S.prod S).CompatibleAction C ρ)
    (rich : s.CofreeComparison ((B.prod B).compatibleAction fit) l)
    (equi : ((B.prod B).onG ρ).Intertwines κ l)
    (j : ChainCompatible D (R.form True).toComplex e)
    (h : InducedAction κ τ e)
    (hit : ∀ a v, e (s.action a v) = R.diagonalHom.forms True a * e v)
    (unit : ∀ g, τ g 1 = 1) :
    Realization B C ρ (e ∘ₗ l) where
  compatibleAction := fit
  grade := j.grade.comp rich.grade
  evaluationModel := full B rich.cofree_bijective h equi
  d u := by
    obtain ⟨ι, _, c, w, row⟩ := ((B.prod B).onN ρ).orbitExpansion u
    refine ⟨ι, inferInstance, fun i => R.diagonalHom.pull (c i), fun i => e (l (w i)), ?_, ?_⟩
    · intro m
      exact Expansion.map row (e ∘ₗ l) (m, m)
    · change (R.form True).d (e (l u)) = e (l _) + _
      rw [← j.d, rich.d row, map_add, map_sum]
      simp only [hit, DilationHom.tau]
  diagonal g z u hv := by
    change e (l u) = _ at hv
    change e (l (((B.prod B).onG ρ) (g, g) u)) = _
    rw [equi, h.diag, hv, map_smul, unit]

end CofreeForms

open _root_.CategoryTheory OAI.CategoryTheory.DG OAI.CategoryTheory.BigradedDG
open CofreeForms

universe u v

variable {J : Type u} [Category.{v} J] [HasProjections J]
    {x y a b : J} {L : SlotSystem J}
    {X : ChargedSystem.Doubled L S.O} {K : KernelSystem (L.exteriorAction B)}

theorem KernelSystem.Regular.boundedBelow (h : K.Regular) (x : J) :
    BoundedBelow (K.obj x false).cx 0 :=
  boundedBelow_inducedAction (h x) (K.equivariantComplex x false) (chainCompatible_map (K.eval x))
    (form_boundedBelow (L.split B x).positive)

namespace CofreeForms

variable (w : KoszulComparison B X K)

def eta (x : J) : X.obj x false →ₗ[ℂ] (L.dilationGroup R x).Form True :=
  chainMap (K.eval x) ∘ₗ w.comparisonMap x false

theorem realization (hp : w.CofreeComparison) (h : K.Regular) (x : J) :
    Realization (L.split B x) (X.obj x false).cx (X.act x false) (eta w x) :=
  point (L.split B x) (w.compatibleAction x false) (hp x false) (w.equi x false)
    (chainCompatible_map (K.eval x)) (h x)
    (K.eval_actOn (w.matchesDgAction x false))
    ((L.exteriorAction B).equivariantDGA x).acts.one

/-! ## Scalar evaluations pass naturally along maps and splittings -/

section Scalar
variable {D : TensorCoefficients J} {α : D.Action L O} (F : KernelSystem α)

private def evaluateComparison (x : J) : F.obj x false →ₗ[ℂ] D.A x :=
  chainMap (F.eval x)

private theorem scalar_map {f : x ⟶ y} (hf : Active f) (v : F.obj x false)
    (z : ℂ) (t : evaluateComparison F x v = z • 1) :
    evaluateComparison F y (chainMap (F.map hf false) v) = z • 1 := by
  have e :
      evaluateComparison F y (chainMap (F.map hf false) v) = D.map hf (evaluateComparison F x v) :=
    congrArg (fun q => chainMap q v) (F.natural_eval hf)
  rw [e, t, map_smul, map_one]

private theorem scalar_split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (v : F.obj x false)
    (z : ℂ) (t : evaluateComparison F x v = z • 1) :
    TensorProduct.map (evaluateComparison F a) (evaluateComparison F b)
      (chainMap (F.split c .unmarked) v) =
      z • ((1 : D.A a) ⊗ₜ[ℂ] (1 : D.A b)) := by
  have e : (D.split c) (evaluateComparison F x v) =
      TensorProduct.map (evaluateComparison F a) (evaluateComparison F b) (chainMap (F.split c .unmarked) v) :=
    congrArg (fun q => chainMap q v) (F.split_eval c)
  rw [t, map_smul, map_one] at e
  exact e.symm

end Scalar

theorem eta_map {f : x ⟶ y} (hf : Active f) (u : X.obj x false)
    (z : ℂ) (t : eta w x u = z • 1) :
    eta w y (chainMap (X.map hf false) u) = z • 1 := by
  erw [eta, LinearMap.comp_apply, w.map]
  exact scalar_map K hf _ z t

theorem eta_split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q) (u : X.obj x false)
    (z : ℂ) (t : eta w x u = z • 1) :
    TensorProduct.map (eta w a) (eta w b) (chainMap (X.split c .unmarked) u) =
      z • ((1 : (L.dilationGroup R a).Form True) ⊗ₜ[ℂ] (1 : (L.dilationGroup R b).Form True)) := by
  erw [eta, eta, ← TensorProduct.map_map, w.split]
  exact scalar_split K c _ z t

variable (H : ∀ x, Realization (L.split B x) (X.obj x false).cx (X.act x false) (eta w x))

theorem natural {f : x ⟶ y} (hf : Active f)
    (φ : (L.dilationGroup S x).O) (ψ : (L.dilationGroup S y).O)
    (e : ∀ g, ev g ψ = ev (L.pull hf g) φ) :
    chainMap (X.map hf false) ((H x).includeConstants φ) = (H y).includeConstants ψ := by
  refine (H y).detect fun v => ?_
  rw [← X.act_map hf false, (H y).code, e]
  exact eta_map w hf _ _ ((H x).code (L.pull2 hf v) φ)

private theorem tensor_detect {U V W Y I Z : Type}
    [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    (f : I → U →ₗ[ℂ] W) (g : Z → V →ₗ[ℂ] Y)
    (hf : ∀ {u v}, (∀ i, f i u = f i v) → u = v)
    (hg : ∀ {u v}, (∀ i, g i u = g i v) → u = v)
    {s t : U ⊗[ℂ] V}
    (h : ∀ i j, TensorProduct.map (f i) (g j) s = TensorProduct.map (f i) (g j) t) :
    s = t := by

  refine prodL_ext fun l => hg fun j => dual_ext fun k => ?_
  change (k ∘ₗ g j) (contractLeft l s) = (k ∘ₗ g j) (contractLeft l t)
  have e : contractRight (k ∘ₗ g j) s = contractRight (k ∘ₗ g j) t :=
    hf fun i => by rw [← contractRight_map, ← contractRight_map, h]
  rw [← contractions_commute, ← contractions_commute, e]

omit [Group P] in
private theorem exists_combined_parameters {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (i : (L.slotsAt a → P) × (L.slotsAt a → P)) (j : (L.slotsAt b → P) × (L.slotsAt b → P)) :
    ∃ v, L.part2 c.fst v = i ∧ L.part2 c.snd v = j := by
  obtain ⟨v, hv⟩ := (L.parts c).surjective (i.1, j.1)
  obtain ⟨u, hu⟩ := (L.parts c).surjective (i.2, j.2)
  have vx := congrArg Prod.fst hv
  have uy := congrArg Prod.snd hu
  exact ⟨(v, u), Prod.ext vx (congrArg Prod.fst hu), Prod.ext (congrArg Prod.snd hv) uy⟩

theorem split {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (φ : (L.dilationGroup S x).O)
    (α : (L.dilationGroup S a).O) (β : (L.dilationGroup S b).O)
    (e : ∀ g, ev g φ = ev (L.part c.fst g) α * ev (L.part c.snd g) β) :
    chainMap (X.split c .unmarked) ((H x).includeConstants φ) = (H a).includeConstants α ⊗ₜ[ℂ]
      (H b).includeConstants β := by
  refine tensor_detect
    (fun i => eta w a ∘ₗ X.act a false i)
    (fun j => eta w b ∘ₗ X.act b false j)
    (H a).detect (H b).detect ?_
  intro i j
  obtain ⟨v, rfl, rfl⟩ := exists_combined_parameters c i j
  refine (TensorProduct.map_map (eta w a) (eta w b) (X.act a false (L.part2 c.fst v))
    (X.act b false (L.part2 c.snd v)) (chainMap (X.split c .unmarked) ((H x).includeConstants φ))).symm.trans ?_
  refine (congrArg (TensorProduct.map (eta w a) (eta w b))
    (X.act_split c .unmarked v ((H x).includeConstants φ)).symm).trans ?_
  refine (eta_split w c _ _ ((H x).code v φ)).trans ?_
  rw [TensorProduct.map_tmul, LinearMap.comp_apply, LinearMap.comp_apply,
    (H a).code, (H b).code, e]
  rw [TensorProduct.smul_tmul_smul]
  rfl

end CofreeForms

theorem KoszulComparison.begins (v : KoszulComparison B X K) (hp : v.CofreeComparison)
    (h : K.Regular) :
    ∃ s : ChargeTruncation.UnmarkedCoordinates S X, ∀ x φ,
      (show (L.dilationGroup R x).Form True from chainMap (K.eval x)
          (v.comparisonMap x false (s.coordinateMap x φ))) =
        ev 1 φ • 1 := by
  have H := CofreeForms.realization v hp h
  exact ⟨{
    boundedSystem := ⟨fun x => (H x).boundedBelow, v.compatibleAction⟩
    coordinateMap := fun x => (H x).includeConstants
    quasiIso := fun x => (H x).quasiIso
    equivariant := fun x => (H x).equivariant
    natural := fun hf => CofreeForms.natural v H hf
    split := fun c => CofreeForms.split v H c
  }, fun x => (H x).center⟩

end

end OAI.RepresentationTheory.Graded
