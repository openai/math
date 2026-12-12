module

public import OAI.NumberTheory.Transcendence.Exponential.Flow.GradeBridge
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup
import OAI.NumberTheory.Transcendence.Groups.Group.Equations
import OAI.NumberTheory.Transcendence.Groups.Affine.Euclidean
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Exponential and the Zariski tangent space

For the applicability bridge of the flow theorem, complex part:

* identifies the Lie algebra in dual-number coordinates;
* proves the exponential-chart criterion;
* excludes commuting ideals.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge

open Groups Matrix Filter Topology
open Groups.ZTangent
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {G : Subgroup (GL ι ℂ)}

local notation "M" => Matrix ι ι ℂ

lemma cutOut_iff (K : Type) [Field K] [Algebra K ℂ] (s : Set (GL ι ℂ)) :
    CutOut K s ↔ ZClosed s ∧ DefinedOver K s := by
  constructor
  · intro h
    have he : zClosureOver K s = s := by
      refine (show zClosureOver K s ⊆ s from ?_).antisymm subset_zClosureOver
      exact fun g hg => h g (mem_zClosureOver_iff_GLRelations.mp hg)
    rw [← he]
    exact ⟨zClosed_zClosureOver, definedOver_zClosureOver⟩
  rintro ⟨hc, hd⟩ g hg
  exact (hc.mem_iff_GLRelations hd).mpr hg

public lemma bridgeEquations (s : Set (GL ι ℂ)) :
    (CutOut ℂ s ↔ ZClosed s) ∧ (CutOut ℚ s ↔ ZClosed s ∧ DefinedOver ℚ s) := by
  rw [cutOut_iff, cutOut_iff, and_iff_left (definedOver_complex _)]
  exact ⟨.rfl, .rfl⟩

public theorem Absolute.zClosed (h : Absolute G) : ZClosed (G : Set (GL ι ℂ)) :=
  ((cutOut_iff ..).mp h.cutOut).1

section Jet
open MvPolynomial

lemma eval_coord (D : ZTangent (1 : GL ι ℂ)) (i : Bool × ι × ι) :
    D.eval (fun g => glEntries g i) = (dualEntries (glEquiv 1 D) i).snd := by
  rcases i with ⟨_ | _, i, j⟩
  · exact (D.deriv_matrix_apply regular_units_val i j).symm
  · refine (D.deriv_matrix_apply regular_units_inv i j).symm.trans ?_
    change D.deriv (fun g => (g⁻¹).val) i j = _
    rw [D.deriv_units_inv (f := fun g => g)
      regular_units_val.vMatrix regular_units_inv.vMatrix]
    simp
    rfl

def inCoords := aeval (R := ℂ) fun i : Bool × ι × ι =>
  (regular_glEntries.apply i).coord

lemma inCoords_val (p : MvPolynomial (Bool × ι × ι) ℂ) (g : GL ι ℂ) :
    (inCoords p).val g = aeval (glEntries g) p :=
  comp_aeval_apply (fun i => (regular_glEntries.apply i).coord) (point g) p

lemma jet_inCoords (D : ZTangent (1 : GL ι ℂ)) (p) :
    D.jet (inCoords p) = aeval (dualEntries (glEquiv 1 D)) p := by
  rw [inCoords, comp_aeval_apply]
  congr 1
  ext i
  · rcases i with ⟨_ | _, i,j⟩
    all_goals simp [fst_jet, dualEntries]
  · rw [aeval_X, aeval_X, snd_jet, toDual_apply]
    exact eval_coord D i

lemma mem_lie_complex (X : M) :
    X ∈ lieOf G ↔ GLRelations ℂ (G : Set (GL ι ℂ)) ≤
      RingHom.ker (aeval (dualEntries X)) := by
  obtain ⟨D, rfl⟩ := (glEquiv (1 : GL ι ℂ)).surjective X
  rw [glEquiv_mem_lieOf, mem_subgroupTangent_iff]
  constructor
  · intro h p hp
    rw [RingHom.mem_ker, ← jet_inCoords]
    apply TrivSqZeroExt.ext
    · rw [fst_jet, inCoords_val]
      exact hp 1 G.one_mem
    · rw [snd_jet]
      apply h
      exact mem_vanishingIdeal.mpr fun g hg => (inCoords_val p g).trans (hp g hg)
  intro h a ha
  obtain ⟨p, hp⟩ := regular_GL_iff.mp (regular_coord a)
  have he : inCoords p = a :=
    Subtype.ext (funext fun g => (inCoords_val _ _).trans (hp g))
  have hz := h (show p ∈ GLRelations ℂ (G : Set (GL ι ℂ)) from
    fun g hg => (hp g).trans (mem_vanishingIdeal.mp ha g hg))
  rw [RingHom.mem_ker, ← jet_inCoords, he] at hz
  rw [← snd_jet, hz]
  rfl

public theorem Absolute.lie_iff (h : Absolute G) (X : M) :
    X ∈ lieOf G ↔ Tangent G X := by
  rw [mem_lie_complex, ← (((cutOut_iff ..).mp h.cutOut).2.map_GLRelations ℂ),
    Ideal.map_le_iff_le_comap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker,
    aeval_map_algebraMap, Tangent]

end Jet

open NormedSpace

@[expose] public def cexp (X : M) : GL ι ℂ := (Matrix.isUnit_exp X).unit

lemma val_cexp (X : M) : (cexp X).val = exp X := rfl

lemma val_inv_cexp (X : M) : (cexp X)⁻¹.val = exp (-X) := by
  rw [coe_units_inv, val_cexp, Matrix.exp_neg]

lemma cexp_zero : cexp (0 : M) = 1 := Units.ext (by rw [val_cexp, exp_zero]; rfl)

lemma cexp_add (X : M) (s t : ℂ) :
    cexp ((s+t) • X) = cexp (s • X) * cexp (t • X) := by
  rw [add_smul]
  exact Units.ext (Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t))

section Curve

lemma d_exp (X : M) :
    HasDerivAt (fun t : ℂ => exp (t • X)) X 0 := by
  simpa using! hasDerivAt_exp_smul_const X (0 : ℂ)

def CurveOK (D : ZTangent (1 : GL ι ℂ)) (a : GL ι ℂ → ℂ) : Prop :=
  (∀ X, AnalyticAt ℂ (fun Y => a (cexp Y)) X) ∧
  HasDerivAt (fun t : ℂ => a (cexp (t • glEquiv 1 D))) (D.eval a) 0

lemma curve_entries (D : ZTangent (1 : GL ι ℂ)) (k : Bool × ι × ι) :
    CurveOK D (fun g => glEntries g k) := by
  rw [CurveOK, eval_coord]
  let l (i j) := (Matrix.entryLinearMap ℂ ℂ (m := ι) (n := ι) i j).toContinuousLinearMap
  rcases k with ⟨_ | _, i,j⟩
  · exact ⟨fun _ => ((l i j).analyticAt _).comp (exp_analytic _),
      (l i j).hasFDerivAt.comp_hasDerivAt _ (d_exp (glEquiv 1 D))⟩
  simp only [glEntries_true, val_inv_cexp, ← smul_neg]
  exact ⟨fun _ => ((l i j).analyticAt _).comp ((exp_analytic _).comp analyticAt_id.neg),
      (l i j).hasFDerivAt.comp_hasDerivAt _ (d_exp (-glEquiv 1 D))⟩

open MvPolynomial in
lemma curve_ok (D : ZTangent (1 : GL ι ℂ)) {a} (ha : Regular a) :
    CurveOK D a := by
  obtain ⟨p,hp⟩ := regular_GL_iff.mp ha
  rw [← funext hp]
  clear a ha hp
  induction p using MvPolynomial.induction_on with
  | C =>
    simp only [aeval_C, CurveOK, D.eval_const]
    exact ⟨fun _ => analyticAt_const, hasDerivAt_const _ _⟩
  | add p q hp hq =>
    simp only [map_add, CurveOK, D.eval_add (regular_glEntries.mv_aeval p)
      (regular_glEntries.mv_aeval q)]
    exact ⟨fun _ => (hp.1 _).add (hq.1 _), hp.2.add hq.2⟩
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, CurveOK, D.eval_mul (regular_glEntries.mv_aeval p)
      (regular_glEntries.apply i)]
    have h := curve_entries D i
    exact ⟨fun _ => (hp.1 _).mul (h.1 _), by
      simpa only [zero_smul, cexp_zero] using! hp.2.mul h.2⟩

variable (D : ZTangent (1 : GL ι ℂ))

def curve (a : coords (GL ι ℂ)) (t : ℂ) := a.val (cexp (t • glEquiv 1 D))

lemma derivative_curve (a) :
    _root_.deriv (curve D a) = curve D (D.leftField a) := by
  funext t
  conv_lhs =>
    rw [← add_zero t, ← deriv_comp_const_add]
  unfold curve
  simp_rw [cexp_add, leftField_eval]
  exact (curve_ok D ((regular_coord a).comp' (regular_const.mul regular_id'))).2.deriv

lemma zero_curve (hD : D ∈ subgroupTangent G)
    (a : coords (GL ι ℂ)) (ha : a ∈ vanishingIdeal (G : Set (GL ι ℂ))) :
    curve D a = fun _ => 0 := by
  have hz (n) : iteratedDeriv n (curve D a) 0 = 0 := by
    induction n generalizing a with
    | zero =>
      rw [iteratedDeriv_zero, curve, zero_smul, cexp_zero]
      exact mem_vanishingIdeal.mp ha _ G.one_mem
    | succ n ih =>
      rw [iteratedDeriv_succ', derivative_curve]
      exact ih _ (mem_subgroupTangent_iff_mapsTo.mp hD ha)
  have han (t) : AnalyticAt ℂ (curve D a) t :=
    ((curve_ok D (regular_coord a)).1 _).comp (analyticAt_id.smul analyticAt_const)
  apply AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => han t)
    (fun _ _ => analyticAt_const) (z₀ := 0)
  exact analyticOrderAt_eq_top.mp (top_unique (ENat.forall_natCast_le_iff_le.mp fun n _ =>
    (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (han _)).mpr fun i _ => hz i))

end Curve

public theorem cexp_mem (hG : ZClosed (G : Set (GL ι ℂ))) {X : M} (hX : X ∈ lieOf G) :
    cexp X ∈ G := by
  obtain ⟨D,rfl⟩ := (glEquiv (1 : GL ι ℂ)).surjective X
  change cexp _ ∈ (G : Set (GL ι ℂ))
  rw [← hG.zClosure_eq, mem_zClosure_iff]
  intro a ha
  have h := zero_curve D (glEquiv_mem_lieOf.mp hX) a (mem_vanishingIdeal.mpr ha)
  simpa only [curve, one_smul] using congrFun h 1

omit [DecidableEq ι] in
lemma dual_help (W : Submodule ℂ (Module.Dual ℂ M)) (l : Module.Dual ℂ M)
    (h : ∀ X ∈ W.dualCoannihilator, l X = 0) : l ∈ W := by
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator]
  exact h

lemma scalar_curve (l : Module.Dual ℂ M) (hl : ∀ X ∈ lieOf G, l X = 0) :
    ∃ f : M → ℂ, HasStrictFDerivAt f l.toContinuousLinearMap 0 ∧
      ∀ X, cexp X ∈ G → f X = 0 := by
  let J := vanishingIdeal (G : Set (GL ι ℂ))
  let T := (toDual.comp (glEquiv (1 : GL ι ℂ)).symm.toLinearMap).flip
  have mem : l ∈ (J.restrictScalars ℂ).map T := by
    apply dual_help
    rintro X h
    apply hl _
    rw [← (glEquiv (1 : GL ι ℂ)).apply_symm_apply X, glEquiv_mem_lieOf, mem_subgroupTangent_iff]
    exact fun a ha => (Submodule.mem_dualCoannihilator _).mp h _ ⟨a,ha,rfl⟩
  obtain ⟨a,ha,rfl⟩ := mem
  let f := fun X => a.val (cexp X)
  refine ⟨f, ?_, fun _ hx => mem_vanishingIdeal.mp ha _ hx⟩
  have han : AnalyticAt ℂ f 0 := (curve_ok 0 (regular_coord a)).1 _
  suffices (T a).toContinuousLinearMap = fderiv ℂ f 0 by rw [this]; exact han.hasStrictFDerivAt
  refine ContinuousLinearMap.ext fun X => ?_
  change toDual ((glEquiv _).symm X) a = _
  rw [toDual_apply]
  have h1 := (curve_ok ((glEquiv _).symm X) (regular_coord a)).2
  rw [LinearEquiv.apply_symm_apply] at h1
  apply h1.unique
  simpa only [one_smul] using! han.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0
    ((hasDerivAt_id _).smul_const X) (by simp)

lemma vec_curve (q : M →ₗ[ℂ] M) (hq : ∀ X ∈ lieOf G, q X = 0) :
    ∃ f : M → M, HasStrictFDerivAt f q.toContinuousLinearMap 0 ∧
      ∀ X, cexp X ∈ G → f X = 0 := by
  let b := Module.finBasis ℂ M
  let l := fun i => (b.coord i).comp q
  choose f h hz using fun i => scalar_curve (l i) (G := G) (fun X hx => by simp [l,hq X hx])
  refine ⟨fun X => ∑ i, f i X • b i, ?_, fun X hx => Finset.sum_eq_zero fun i _ => by
    rw [hz i X hx, zero_smul]⟩
  have he : q.toContinuousLinearMap =
      ∑ i, (l i).toContinuousLinearMap.smulRight (b i) :=
    ContinuousLinearMap.ext fun X => by
      rw [_root_.sum_apply]
      exact (b.sum_repr (q X)).symm
  rw [he]
  exact HasStrictFDerivAt.fun_sum fun i _ => (h i).smul_const _

/-- Locally at zero, `cexp X ∈ G` is equivalent to `X ∈ lieOf G`. -/
public theorem cexp_local (hG : ZClosed (G : Set (GL ι ℂ))) :
    ∀ᶠ X in 𝓝 (0 : M), cexp X ∈ G → X ∈ lieOf G := by
  let L := (lieOf G).toSubmodule
  obtain ⟨p,hp⟩ := (LinearMap.id : L →ₗ[ℂ] L).exists_extend
  let P := L.subtype.comp p
  have hP (X) : P X ∈ lieOf G := (p X).property
  have pe (X) (hx : X ∈ lieOf G) : P X = X :=
    congrArg Subtype.val (LinearMap.congr_fun hp ⟨X,hx⟩)
  obtain ⟨f,dh,hz⟩ := vec_curve (LinearMap.id - P) (G := G)
    (fun X hx => by rw [LinearMap.sub_apply, pe X hx, LinearMap.id_apply, sub_self])
  have hh : HasStrictFDerivAt (fun X => f X + P X)
      (ContinuousLinearEquiv.refl ℂ M).toContinuousLinearMap 0 := by
    have e : (ContinuousLinearEquiv.refl ℂ M).toContinuousLinearMap =
        (LinearMap.id - P).toContinuousLinearMap + P.toContinuousLinearMap :=
      ContinuousLinearMap.ext fun X => (sub_add_cancel X (P X)).symm
    rw [e]
    exact dh.add P.toContinuousLinearMap.hasStrictFDerivAt
  have t : Tendsto P (𝓝 0) (𝓝 0) := by simpa using P.continuous_of_finiteDimensional.tendsto 0

  filter_upwards [hh.eventually_left_inverse, t.eventually hh.eventually_left_inverse]
      with X hx hx' h
  rw [hz X h, zero_add] at hx
  rw [hz _ (cexp_mem hG (hP X)), zero_add, pe _ (hP X)] at hx'
  rw [hx.symm.trans hx']
  exact hP X

/-! ## Exponentials of ideals in an almost simple group -/

lemma continuous_cexp : Continuous (cexp (ι := ι)) := by
  refine Units.continuous_iff.mpr ⟨exp_continuous, ?_⟩
  simp_rw [val_inv_cexp]
  exact exp_continuous.comp continuous_neg

def sheet (V : Submodule ℂ M) := Set.range (fun X : V => cexp X.val)

lemma connected_univ_complex (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    IsConnected (Set.univ : Set E) := by
  let := NormedSpace.restrictScalars ℝ ℂ E
  exact convex_univ.isConnected Set.univ_nonempty

lemma sheet_zConnected (V : Submodule ℂ M) : ZConnected (sheet V) := by
  have h : Continuous (fun X : V => cexp X.val) :=
    continuous_cexp.comp continuous_subtype_val
  have pre : ∀ s, @IsOpen _ (zariski (GL ι ℂ)) s →
      IsOpen ((fun X : V => cexp X.val) ⁻¹' s) :=
    fun s hs => h.isOpen_preimage s (euclidean_le_zariski _ hs)
  let := zariski (GL ι ℂ)
  have hz : @Continuous V _ _ (zariski (GL ι ℂ)) (fun X => cexp X.val) :=
    ⟨pre⟩
  rw [ZConnected, sheet, ← Set.image_univ]
  exact (connected_univ_complex V).image _ hz.continuousOn

variable [TangentTheory]

lemma Absolute.sheet_dens (h : Absolute G)
    (V : Submodule ℂ M) (hV : V ≠ ⊥) (hs : V ≤ (lieOf G).toSubmodule)
    (hLie : ∀ X ∈ lieOf G, ∀ Y ∈ V, ⁅X,Y⁆ ∈ V) :
    zSubgroupClosure (sheet V) = G := by
  have stab : RepStable (adjointRep G) (V.comap (lieOf G).toSubmodule.subtype) :=
    h.zClosed.lieAPI.repStable h.connected coeffRegular_adjointRep _ (by
      intro x v hv
      rw [lieDeriv_adjointRep]
      exact hLie _ x.property _ hv)
  have conj (g : G) : Set.MapsTo (MulAut.conj g.val) (sheet V) (sheet V) := by
    rintro _ ⟨⟨X,hX⟩,rfl⟩

    refine ⟨⟨(lieConj g ⟨X,hs hX⟩).val, stab g (v := ⟨X,hs hX⟩) hX⟩, Units.ext ?_⟩
    simp only [val_cexp, coe_lieConj]
    exact Matrix.exp_units_conj _ _
  have hn : ((zSubgroupClosure (sheet V)).subgroupOf G).Normal := by
    constructor
    intro x hx g
    have hr : Regular ((MulAut.conj g.val).toMonoidHom) :=
      (regular_const.mul regular_id').mul regular_const
    exact hr.mapsTo_zSubgroupClosure (conj g) hx
  have sub : zSubgroupClosure (sheet V) ≤ G := by
    rw [zSubgroupClosure_le_iff h.zClosed]
    rintro _ ⟨⟨_,hX⟩,rfl⟩
    exact cexp_mem h.zClosed (hs hX)
  by_contra ne
  have bot := h.normal _ (lt_of_le_of_ne sub ne) (zClosed_zSubgroupClosure _) hn
    ((sheet_zConnected V).zSubgroupClosure ⟨0,cexp_zero⟩)
  apply hV
  rw [Submodule.eq_bot_iff]
  intro X hX
  refine (d_exp X).unique ?_
  have e : (fun t : ℂ => exp (t • X)) = fun _ => 1 := by
    funext t
    have mem : cexp (t • X) ∈ zSubgroupClosure (sheet V) :=
      subset_zSubgroupClosure _ ⟨⟨_,V.smul_mem t hX⟩,rfl⟩
    rw [bot, Subgroup.mem_bot] at mem
    exact congrArg Units.val mem
  rw [e]
  exact hasDerivAt_const _ _

public theorem Absolute.no_commuting (h : Absolute G)
    (V W : Submodule ℂ M) (hV : V ≠ ⊥) (hW : W ≠ ⊥)
    (sV : V ≤ (lieOf G).toSubmodule)
    (sW : W ≤ (lieOf G).toSubmodule)
    (lV : ∀ X ∈ lieOf G, ∀ Y ∈ V, ⁅X,Y⁆ ∈ V)
    (lW : ∀ X ∈ lieOf G, ∀ Y ∈ W, ⁅X,Y⁆ ∈ W)
    (hc : ∀ X ∈ V, ∀ Y ∈ W, ⁅X,Y⁆ = 0) : False := by
  have le : G ≤ Subgroup.centralizer (G : Set (GL ι ℂ)) := by
    nth_rw 1 [← h.sheet_dens W hW sW lW]
    rw [← h.sheet_dens V hV sV lV, centralizer_zSubgroupClosure,
      zSubgroupClosure_le_iff (zClosed_centralizer _)]
    rintro _ ⟨⟨Y,hY⟩,rfl⟩ _ ⟨⟨X,hX⟩,rfl⟩
    have xy : Commute X Y := sub_eq_zero.mp (hc X hX Y hY)
    exact Units.ext xy.exp_right.exp_left
  obtain ⟨x,y,ne⟩ := h.nonabelian
  exact ne (Subtype.ext (le y.property x.val x.property))

public theorem Absolute.lie_ne (h : Absolute G) : lieOf G ≠ ⊥ := by
  intro e
  have hbot := (h.zClosed.lieAPI.lieOf_le_iff zClosed_subgroup_bot).mp (e ▸ bot_le)
  rw [h.connected.zIdentityComponent_eq] at hbot
  obtain ⟨x,y,ne⟩ := h.nonabelian
  have x1 : x = 1 := Subtype.ext (hbot x.property)
  simp [x1] at ne

end OAI.NumberTheory.Transcendence.Exponential.Flow.Bridge
