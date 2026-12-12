module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormOfHol
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCR
import OAI.NumberTheory.Transcendence.Geo.Analytic.FormStalkGrading

/-! # Identifying holomorphic forms on manifolds

We prove that the map from universal holomorphic forms to smooth forms
is injective and that its image contains the kernel of ∂̄
in pure (n,0) forms. These claims are made for germs; the
converse image inclusion uses filtration compatibility
and will be included in later comparison results.

Proof: in a chart build a lift of constant-coefficient holomorphic
forms (more precisely, lift from all exterior forms, killing the
antiholomorphic ideal). The chain rule proves generation of universal
forms by those lifts. Expanding in any basis gives a formula
reconstructing universal forms from their chart expressions.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

open Wirtinger Module
open scoped QuickTower

variable {X : Type} [TopologicalSpace X] [Plots X]
  {x : X} {U V : Opens X}

namespace InChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]

/-! ## Reading smooth germs in a chart -/

private def Shows (e : Chart X E) (a : stalk x) (F : X → Ext E) : Prop :=
  ∃ (U : Opens X) (hx : x ∈ U) (α : Form X U),
    germ hx α = a ∧ ∀ᶠ y in 𝓝 x, α.eval e.symm (e y) = F y

variable {e : Chart X E} (he : x ∈ e.source)
  {a b : stalk x} {F G : X → Ext E}

private lemma shows_germ (hx : x ∈ U) (α : Form X U) :
    Shows e (germ hx α) (fun y => α.eval e.symm (e y)) :=
  ⟨U,hx,α,rfl,Eventually.of_forall fun _ => rfl⟩

private lemma shows_zero : Shows e (0 : stalk x) (fun _ => 0) :=
  ⟨⊤, trivial, 0, map_zero _, Eventually.of_forall fun _ => eval_zero ..⟩

private lemma Shows.congr (ha : Shows e a F) (h : F =ᶠ[𝓝 x] G) : Shows e a G := by
  obtain ⟨U,hx,α,ha,hf⟩ := ha
  exact ⟨U,hx,α,ha,(hf.and h).mono fun _ hy => hy.1.trans hy.2⟩

include he

private lemma shows_inj (ha : Shows e a F) (hb : Shows e b G) :
    a = b ↔ F =ᶠ[𝓝 x] G := by
  obtain ⟨U,hx,α,rfl,hf⟩ := ha
  obtain ⟨V,hx',β,rfl,hg⟩ := hb
  rw [germ_eq]
  refine eventually_congr ?_
  filter_upwards [e.open_source.eventually_mem he,hf,hg] with y he hf hg
  rw [eqAt_chart e he,hf,hg]

private lemma Shows.add (ha : Shows e a F) (hb : Shows e b G) :
    Shows e (a + b) (fun y => F y + G y) := by
  obtain ⟨U,hx,α,rfl,hf⟩ := ha
  obtain ⟨V,hx',β,rfl,hg⟩ := hb
  have h : x ∈ U ⊓ V := ⟨hx,hx'⟩
  refine ⟨_,h,restr inf_le_left α + restr inf_le_right β,
    by rw [map_add, germ_restr, germ_restr], ?_⟩
  filter_upwards [e.open_source.eventually_mem he,TopSite.eventually_mem h,hf,hg]
    with y he hy hf hg
  rw [eval_add,eval_restr (e.tests_symm he hy),eval_restr (e.tests_symm he hy),hf,hg]

private lemma Shows.mul (ha : Shows e a F) (hb : Shows e b G) :
    Shows e (a * b) (fun y => F y * G y) := by
  obtain ⟨U,hx,α,rfl,hf⟩ := ha
  obtain ⟨V,hx',β,rfl,hg⟩ := hb
  have h : x ∈ U ⊓ V := ⟨hx,hx'⟩
  refine ⟨_,h,restr inf_le_left α * restr inf_le_right β,
    by rw [map_mul, germ_restr, germ_restr], ?_⟩
  filter_upwards [e.open_source.eventually_mem he,TopSite.eventually_mem h,hf,hg]
    with y he hy hf hg
  rw [eval_mul,eval_restr (e.tests_symm he hy),eval_restr (e.tests_symm he hy),hf,hg]

private lemma shows_sum {I : Type*} {a : I → stalk x} {F : I → X → Ext E}
    (ha : ∀ i, Shows e (a i) (F i)) (s : Finset I) :
    Shows e (∑ i ∈ s, a i) (fun y => ∑ i ∈ s, F i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact shows_zero
  | insert i s hin ih =>
    simp only [Finset.sum_insert hin]
    exact (ha i).add he ih

private lemma shows_of {f : X → ℂ} (hf : HolAt f x) :
    Shows e ((ofHol x).f ((holDiffStalk x).of (holGerm x f)))
      (fun y => algebraMap ℂ _ (f y)) := by
  obtain ⟨U,hx,h⟩ := TopSite.exists_open_forall hf.eventually
  have hf' : HolOn f U := h
  rw [ofHol_of_holGerm hx hf']
  refine (shows_germ hx _).congr ?_
  filter_upwards [e.open_source.eventually_mem he, TopSite.eventually_mem hx] with y he hy
  rw [eval_ofFun (e.tests_symm he hy), e.left_inv he]

omit he

/-! ## Lifting constant forms -/

private local instance alg : Algebra ℂ (holDiffStalk x).Forms :=
  Algebra.compHom _ (algebraMap ℂ (HolOs x))

private lemma alg_eq (z : ℂ) :
    algebraMap ℂ (holDiffStalk x).Forms z =
      (holDiffStalk x).of (algebraMap ℂ (HolOs x) z) := rfl

private lemma Dx_const (z : ℂ) :
    (holDiffStalk x).Dx (algebraMap ℂ _ z) = 0 := by
  have : (holDiffStalk x).dx (algebraMap ℂ _ z) = 0 := Diff.hol_dx_const ..
  rw [← Diff.ι_dx, this, map_zero]

omit [FiniteDimensional ℝ E] in
private lemma hol_plus (ℓ : Cov E) : HolOn (fun y => plus ℓ (e y)) e.openSource :=
  fun _ hy =>
    (holAt_of_analyticAt ((isPlus_plus ℓ).linear.analyticAt _)).comp (e.regAt hy)

private def liftCov (he : x ∈ e.source) : Cov E →ₗ[ℂ] (holDiffStalk x).Forms where
  toFun ℓ := (holDiffStalk x).Dx (holGerm x (fun y => plus ℓ (e y)))
  map_add' ℓ ℓ' := by
    simp only [map_add, add_apply,
      holGerm_add (hol_plus ℓ he) (hol_plus ℓ' he)]
  map_smul' z ℓ := by
    simp only [map_smul, smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [holGerm_mul regAt_const (hol_plus ℓ he),
      holGerm_const, Diff.Dx_mul, Dx_const, mul_zero, add_zero, ← alg_eq, ← Algebra.smul_def]

private def T (he : x ∈ e.source) : Ext E →ₐ[ℂ] (holDiffStalk x).Forms :=
  Ext.lift (liftCov he) (fun _ =>
    (holDiffStalk x).cdga.mul_self_odd odd_one ((holDiffStalk x).Dx_mem _))

include he

private lemma T_ι (ℓ : Cov E) :
    T he (Ext.ι ℓ) = (holDiffStalk x).Dx (holGerm x (fun y => plus ℓ (e y))) := by
  rw [T, Ext.lift_ι]
  rfl

private lemma T_twist (a : Ext E) : T he (Ext.twist 1 0 a) = T he a :=
  DFunLike.congr_fun (show (T he).comp (Ext.twist 1 0) = T he by
    ext; simp [Ext.twist_ι, T_ι]) a

private lemma shows_T (a : Ext E) :
    Shows e ((ofHol x).f (T he a)) (fun _ => Ext.twist 1 0 a) := by
  induction a using Ext.induction with
  | algebraMap z =>
    rw [AlgHom.commutes, AlgHom.commutes, alg_eq, ← holGerm_const]
    exact shows_of he regAt_const
  | add a b ha hb =>
    rw [map_add, map_add, map_add]
    exact ha.add he hb
  | mul a b ha hb =>
    rw [map_mul, map_mul, map_mul]
    exact ha.mul he hb
  | ι ℓ =>
    rw [T_ι, ofHol_Dx_holGerm he (hol_plus ℓ)]
    refine (shows_germ _ _).congr ?_
    filter_upwards [e.open_source.eventually_mem he] with y hy
    have hl : (fun z => plus ℓ (e z)) ∘ e.symm =ᶠ[𝓝 (e y)] plus ℓ :=
      (e.eventually_right_inv (e.map_source hy)).mono fun _ hz => congrArg (plus ℓ) hz
    rw [eval_d_ofFun (e.tests_symm hy hy), hl.fderiv_eq, (plus ℓ).fderiv, Ext.twist_ι]
    simp

/-! ## The chain rule implies generation -/

omit he

private inductive Span (he : x ∈ e.source) : (holDiffStalk x).Forms → Prop where
  | gen (a : HolOs x) (v : Ext E) : Span he ((holDiffStalk x).of a * T he v)
  | add {a b : (holDiffStalk x).Forms} : Span he a → Span he b → Span he (a + b)

include he

private lemma span_of (a : HolOs x) : Span he ((holDiffStalk x).of a) := by
  simpa using Span.gen (he:=he) a 1

private lemma span_sum {I : Type*} (s : Finset I) {f : I → (holDiffStalk x).Forms}
    (hf : ∀ i, Span he (f i)) : Span he (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using span_of he 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih

private lemma span_mul {a b : (holDiffStalk x).Forms} (ha : Span he a) (hb : Span he b) : Span he (a*b) := by
  induction ha with
  | add _ _ ih ih' => rw [add_mul]; exact ih.add ih'
  | gen a v =>
    induction hb with
    | add _ _ ih ih' => rw [mul_add]; exact ih.add ih'
    | gen b w =>
      rw [mul_assoc, ← mul_assoc (T he v), ← Diff.of_comm, mul_assoc _ (T he v),
        ← mul_assoc, ← map_mul, ← map_mul]
      exact Span.gen ..

omit he

private lemma span_all {J : Type} [Fintype J] {e : Chart X (J → ℂ)}
    (he : x ∈ e.source) (a : (holDiffStalk x).Forms) : Span he a := by
  induction a using Diff.units_forms_induction with
  | of a => exact span_of ..
  | mul _ _ ha hb => exact span_mul he ha hb
  | add _ _ ha hb => exact ha.add hb
  | Dx a =>
    let u (j : J) (y : X) := e y j
    have hu (j : J) : HolAt (u j) x := regAt_pi.mp (e.regAt he) j
    let z := fun j => holGerm x (u j)
    have hz (j) : ∃ v, T he v = (holDiffStalk x).Dx (z j) := by
      let L : (J → ℂ) →L[ℂ] ℂ := .proj j
      exact ⟨Ext.ι (L.restrictScalars ℝ), by rw [T_ι, plus_restrictScalars]; rfl⟩

    let f := a.rep ∘ e.symm
    have hf : AnalyticAt ℂ f (e x) :=
      (RegAt.comp (g:=a.rep) (by rw [e.left_inv he]; exact a.holAt_rep)
        (e.symm_regAt (e.map_source he))).analyticAt
    have heq : HolRing.op f z = a := by
      refine (op_holGerm hu f hf).trans ((holGerm_congr ?_).trans a.holGerm_rep)
      exact (e.eventually_left_inv he).mono (fun _ hy => congrArg a.rep hy)
    have hw : AnalyticAt ℂ f (HolRing.value ∘ z) := by
      rw [show HolRing.value ∘ z = e x from funext (fun j => value_holGerm (hu j))]
      exact hf
    have hd : (holDiffStalk x).dx (HolRing.op f z) =
        ∑ j, HolRing.op (HolRing.pd j f) z • (holDiffStalk x).dx (z j) :=
      Diff.hol_dx_op _ hw
    rw [← heq, ← Diff.ι_dx, hd, map_sum]
    refine span_sum he _ (fun j => ?_)
    obtain ⟨v,hv⟩ := hz j
    rw [map_smul, Diff.ι_dx, Diff.smul_def, ← hv]
    exact Span.gen ..

/-! ## Reconstruction -/

variable {I : Type*} [Fintype I] (b : Basis I ℂ (Ext E))

private def pack (he : x ∈ e.source) (b : Basis I ℂ (Ext E))
    (F : X → Ext E) : (holDiffStalk x).Forms :=
  ∑ i, (holDiffStalk x).of (holGerm x (fun y => b.repr (F y) i)) * T he (b i)

omit [NormedSpace ℂ E] [Plots E] [IsHolModel E] [Fintype I] in
private lemma hol_coeff (h : HolAt F x) (i : I) : HolAt (fun y => b.repr (F y) i) x :=
  (holAt_of_analyticAt ((b.coord i).toContinuousLinearMap.analyticAt _)).comp h

include he

private lemma shows_pack (h : HolAt F x) :
    Shows e ((ofHol x).f (pack he b F)) (fun y => Ext.twist 1 0 (F y)) := by
  rw [pack, map_sum]
  refine (shows_sum he (F:=fun i y => b.repr (F y) i • Ext.twist 1 0 (b i))
    (fun i => ?_) _).congr ?_
  · rw [map_mul]
    simp only [Algebra.smul_def]
    exact (shows_of he (hol_coeff b h i)).mul he (shows_T he _)
  exact Eventually.of_forall (fun y => by simp only [← map_smul, ← map_sum, b.sum_repr])

private lemma pack_congr (h : F =ᶠ[𝓝 x] G) : pack he b F = pack he b G := by
  refine Finset.sum_congr rfl (fun i _ => ?_)
  have eq : (fun y => b.repr (F y) i) =ᶠ[𝓝 x] fun y => b.repr (G y) i :=
    h.fun_comp (fun t => b.repr t i)
  rw [holGerm_congr eq]

private lemma pack_zero : pack he b (fun _ => 0) = 0 := by simp [pack]

private lemma pack_add (hf : HolAt F x) (hg : HolAt G x) :
    pack he b (fun y => F y + G y) = pack he b F + pack he b G := by
  simp [pack, holGerm_add (hol_coeff b hf _) (hol_coeff b hg _), add_mul,
    Finset.sum_add_distrib]

private lemma pack_gen (a : HolOs x) (v : Ext E) :
    pack he b (fun y => a.rep y • v) = (holDiffStalk x).of a * T he v := by
  conv_rhs => rw [← b.sum_repr v, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, holGerm_mul a.holAt_rep regAt_const,
    HolOs.holGerm_rep, holGerm_const]
  rw [map_mul, mul_assoc, ← alg_eq, Algebra.smul_def]

private lemma reconstruct {a : (holDiffStalk x).Forms} (ha : Span he a) :
    ∃ F, HolAt F x ∧ pack he b F = a ∧ ∀ y, Ext.twist 1 0 (F y) = F y := by
  induction ha with
  | gen a v =>
    exact ⟨fun y => a.rep y • Ext.twist 1 0 v, a.holAt_rep.smul regAt_const,
      by rw [pack_gen, T_twist], by simp⟩
  | add _ _ ih ih' =>
    obtain ⟨F,hf,rfl,tf⟩ := ih
    obtain ⟨G,hg,rfl,tg⟩ := ih'
    exact ⟨_, hf.add hg, pack_add he b hf hg, by simp [tf,tg]⟩

omit he

private lemma injective {J : Type} [Fintype J] {e : Chart X (J → ℂ)} (he : x ∈ e.source) :
    Function.Injective (ofHol x).f := by
  apply (injective_iff_map_eq_zero _).mpr
  intro a h
  let b := Module.finBasis ℂ (Ext (J → ℂ))
  obtain ⟨F,hf,rfl,tf⟩ := reconstruct he b (span_all he a)
  have hs := shows_pack he b hf
  simp only [tf] at hs
  rw [pack_congr he b ((shows_inj he hs shows_zero).mp h), pack_zero]

end InChart

open InChart

variable [CManifold X]

theorem ofHol_injective (x : X) : Function.Injective (ofHol x).f := by
  obtain ⟨n,e,he⟩ := CManifold.exists_dim x
  exact InChart.injective he

theorem ofHol_embeds (x : X) : (ofHol x).toGA.Embeds :=
  GA.Hom.embeds_of_injective _ GA.Exterior.isInternal (stalk_graded x) (ofHol_injective x)

theorem exists_ofHol {α : Form X U} {n : ℤ} (h : α.HasType n 0) (hd : dbar α = 0)
    (hx : x ∈ U) :
    ∃ a ∈ (holDiffStalk x).cdga.deg n, (ofHol x).f a = germ hx α := by
  obtain ⟨k,e,he⟩ := CManifold.exists_dim x
  let F := fun y => α.eval e.symm (e y)
  have hf : HolAt F x :=
    (holAt_of_analyticAt (h.analyticAt_eval hd (e.symm_regAt (e.map_source he))
      (e.tests_symm he hx))).comp (e.regAt he)
  let b := Module.finBasis ℂ (Ext (Cn k))
  have eq : (ofHol x).f (pack he b F) = germ hx α := by
    rw [shows_inj he (shows_pack he b hf) (shows_germ hx α)]
    filter_upwards [e.open_source.eventually_mem he] with y hy
    simp [F, (h.eval (e.symm_regAt (e.map_source hy))).twist_eq]
  refine ⟨_, (ofHol_embeds x).mem ?_, eq⟩
  rw [eq]
  exact (show α.HasDeg n by simpa using h.deg).germ hx

end Form
end OAI.NumberTheory.Transcendence.Analytic
