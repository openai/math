module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira.Generation
-- For private positivity calculation of Fubini–Study
import all OAI.NumberTheory.Transcendence.Geo.Kahler.Projective
import OAI.NumberTheory.Transcendence.Geo.Analytic.Bump

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Basic calculus of curvatures, existence of metrics, Fubini–Study. -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira

open Analytic Analytic.Kahler Analytic.Form
open Filter TopologicalSpace
open scoped Topology ComplexConjugate

variable {X : Type} [TopologicalSpace X] [Plots X] [CManifold X]

section
variable {U V : Opens X}

public def expForm (u : Form X U) : Form X U :=
  ofFun (Complex.exp ∘ u.value) fun _ hx =>
    (smoothAt_iff.mpr (Eventually.of_forall (fun _ =>
      Complex.contDiff_exp.contDiffAt))).comp (u.smoothOn_value hx)

public lemma value_expForm (u : Form X U) {x} (hx : x ∈ U) :
    (expForm u).value x = Complex.exp (u.value x) := value_ofFun hx

public lemma deg_expForm (u : Form X U) : (expForm u).HasDeg 0 := hasDeg_ofFun _

public lemma unit_expForm (u : Form X U) : IsUnit (expForm u) :=
  isUnit_ofFun _ (fun _ _ => Complex.exp_ne_zero _)

private lemma d_expForm {u : Form X U} (hu : u.HasDeg 0) :
    d (expForm u) = expForm u * d u := by
  refine Form.ext fun _ p t ht => ?_
  unfold expForm
  have h := ((u.smoothOn_value ht.mem).comp ht.smoothAt).differentiableAt.hasFDerivAt.cexp
  have dv := eval_d_ofFun (hf := u.smoothOn_value) ht
  rw [hu.ofFun_value] at dv
  erw [eval_d_ofFun ht, eval_mul, eval_ofFun ht, dv, ← Algebra.smul_def, ← map_smul]
  exact congrArg Ext.ι h.fderiv

private lemma deg_type {u : Form X U} (hu : u.HasDeg 0) : u.HasType 0 0 :=
  hu.ofFun_value ▸ hasType_ofFun _

public lemma del_expForm {u : Form X U} (hu : u.HasDeg 0) :
    del (expForm u) = expForm u * del u := by
  have t (a : Form X U) (ha : a.HasDeg 0) : twist (-1) 1 a = a := by
    simp [(deg_type ha).twist_eq]
  rw [del_def, t _ (deg_expForm _), d_expForm hu, map_mul, t _ (deg_expForm _),
    del_def, t _ hu, mul_smul_comm, mul_sub]

public lemma ddbar_restr (le : V ≤ U) (u : Form X U) :
    ddbar (restr le u) = restr le (ddbar u) := by
  rw [ddbar, dbar_restr, del_restr, ddbar, map_smul]

public lemma ddbar_bar (u : Form X U) : ddbar (bar u) = bar (ddbar u) := by
  rw [ddbar, ddbar, dbar_bar, del_bar, dbar_del, map_neg, bar_smul]
  simp [neg_div, map_ofNat]

private lemma ddbar_d (u : Form X U) : d (ddbar u) = 0 := by
  rw [ddbar, map_smul, ← del_add_dbar, del_del, dbar_del, dbar_dbar, map_zero,
    neg_zero, add_zero, smul_zero]

/-- Log norm squared. -/
@[expose] public def lns (z : ℂ) := Real.log (‖z‖ ^ 2)

omit [CManifold X] in
private lemma rlogAt {f : X → ℝ} {x} (hf : SmoothAt f x) (hne : f x ≠ 0) :
    SmoothAt (fun y => (Real.log (f y) : ℂ)) x := by
  have h : SmoothAt Real.log (f x) :=
    smoothAt_iff.mpr (by
      filter_upwards [eventually_ne_nhds hne] with y hy
      exact Real.contDiffAt_log.mpr hy)
  exact (h.comp hf).ofReal

omit [CManifold X] in
private lemma sqnormAt {f : X → ℂ} {x} (hf : SmoothAt f x) :
    SmoothAt (fun y => ‖f y‖ ^ 2) x := by
  have h : SmoothAt (fun z : ℂ => ‖z‖ ^ 2) (f x) :=
    smoothAt_iff.mpr (Eventually.of_forall fun z => contDiffAt_id.norm_sq (𝕜 := ℝ))
  exact h.comp hf

private lemma ddbar_log {f : X → ℂ} (hf : HolOn f U) (hn : ∀ x ∈ U, f x ≠ 0) :
    ∃ u : Form X U, u.HasDeg 0 ∧ ddbar u = 0 ∧ ∀ x ∈ U, u.value x = lns (f x) := by
  have pos x hx := pow_pos (norm_pos_iff.mpr (hn x hx)) 2
  let u : Form X U := ofFun (fun x => lns (f x)) fun x hx =>
    rlogAt (sqnormAt (hf hx).smoothAt) (pos x hx).ne'
  have hu : u.HasDeg 0 := hasDeg_ofFun _
  refine ⟨u, hu, ?_, fun _ hx => value_ofFun hx⟩
  let g := ofFun f hf.smoothOn
  have dg : g.HasDeg 0 := hasDeg_ofFun _
  have hg : IsUnit g := isUnit_ofFun _ hn
  have hol : dbar g = 0 := dbar_ofFun hf
  have E : del g = g * del u := by
    have eq : expForm u = bar g * g := by
      refine (deg_expForm _).ext (dg.bar.mul dg) fun x hx => ?_
      dsimp only [g, u]
      erw [value_expForm _ hx, value_ofFun hx, value_mul, value_bar, value_ofFun hx,
        lns, ← Complex.ofReal_exp, Real.exp_log (pos x hx), mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    apply (hg.map bar).mul_left_cancel
    have H := del_expForm hu
    rwa [eq, del_mul, dg.bar.sign_eq, zpow_zero, one_smul, del_bar,
      hol, map_zero, zero_mul, zero_add, mul_assoc] at H
  apply hg.mul_left_cancel
  rw [ddbar, del_dbar, mul_smul_comm, mul_neg, mul_zero]
  have H := dbar_del g
  rw [hol, map_zero, neg_zero, E, dbar_mul] at H
  rw [hol, zero_mul, zero_add, dg.sign_eq, zpow_zero, one_smul] at H
  rw [H, neg_zero, smul_zero]

public lemma lns_mul {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    lns (a*b) = lns a + lns b := by
  rw [lns, norm_mul, mul_pow, Real.log_mul (by positivity) (by positivity)]
  rfl

public structure Potential (φ : X → ℝ) (f : X → ℂ) (u : Form X U) : Prop where
  deg : u.HasDeg 0
  eq : ∀ x ∈ U, u.value x = (↑(φ x - lns (f x)) : ℂ)

variable {φ : X → ℝ} {f g : X → ℂ} {u : Form X U}

omit [CManifold X] in
public lemma Potential.restrict (h : Potential φ f u) (le : V ≤ U) :
    Potential φ f (restr le u) :=
  ⟨h.deg.restr le, fun _ hx => (value_restr _ _ hx).trans (h.eq _ (le hx))⟩

omit [CManifold X] in
public lemma Potential.unique {v} (h : Potential φ f u) (h' : Potential φ f v) :
    u = v := h.deg.ext h'.deg fun _ hx => (h.eq _ hx).trans (h'.eq _ hx).symm

omit [CManifold X] in
public lemma Potential.real (h : Potential φ f u) : bar u = u :=
  h.deg.bar.ext h.deg fun x hx => by rw [value_bar, h.eq _ hx, Complex.conj_ofReal]

public lemma ddbar_add (u v : Form X U) : ddbar (u + v) = ddbar u + ddbar v := by
  simp only [ddbar, map_add, smul_add]

public lemma Potential.change_frame (h : Potential φ f u)
    (hf : ∀ x ∈ U, f x ≠ 0) (hg : ∀ x ∈ U, g x ≠ 0) (hfg : HolOn (f/g) U) :
    ∃ v : Form X U, Potential φ g v ∧ ddbar v = ddbar u := by
  have hn x hx : (f/g) x ≠ 0 := div_ne_zero (hf x hx) (hg x hx)
  obtain ⟨a, da, ea, ha⟩ := ddbar_log hfg hn
  refine ⟨u + a, ⟨h.deg.add da, fun x hx => ?_⟩, by rw [ddbar_add, ea, add_zero]⟩
  have H := lns_mul (hn x hx) (hg x hx)
  rw [Pi.div_apply, div_mul_cancel₀ _ (hg x hx)] at H
  rw [value_add, h.eq _ hx, ha _ hx, H, Pi.div_apply]
  push_cast
  abel

public lemma Frames.Represents.curvature {L : Frames X} {η} (h : L.Represents φ η) :
    Curvature η := by
  have E (x : X) : ∃ (U : Opens X) (u : Form X U), x ∈ U ∧
      u.HasDeg 0 ∧ bar u = u ∧ ddbar u = restr le_top η := by
    obtain ⟨_, hf⟩ := L.cover x
    obtain ⟨U, u, hx, d, e, c⟩ := h _ _ hf
    exact ⟨U, u, hx, d, Potential.real ⟨d, e⟩, c⟩

  refine ⟨?_, biproj_eq_self_iff.mp ?_, ?_⟩
  all_goals
    refine ext_of_eqAt fun x _ => ?_
    obtain ⟨U, u, hx, du, r, eq⟩ := E x
    refine (restr_eq_restr le_top le_top).mp ?_ x hx
  · rw [map_zero, ← d_restr, ← eq, ddbar_d]
  · rw [← biproj_restr, ← eq, biproj_eq_self_iff]
    exact (deg_type du).dbar.del.smul _
  · rw [← bar_restr, ← eq, ← ddbar_bar, r]

@[expose] public def Frames.dom (L : Frames X) (f : X → ℂ) : Opens X :=
  ⟨{x | L.frame f x}, isOpen_iff_mem_nhds.mpr fun _ h => L.persist h⟩

private lemma gluing_potential (L : Frames X)
    (h : ∀ f, ∃ u : Form X (L.dom f), Potential φ f u) :
    ∃ η, L.Represents φ η := by
  choose u hu using h

  have agree (f g) x (_ : x ∈ (⊤ : Opens X)) (hf : x ∈ L.dom f) (hg : x ∈ L.dom g) :
      (ddbar (u f)).EqAt (ddbar (u g)) x := by
    refine (restr_eq_restr inf_le_left inf_le_right).mp ?_ x ⟨hf,hg⟩
    have l : L.dom f ⊓ L.dom g ≤ L.dom f := inf_le_left
    obtain ⟨v,hv,eq⟩ := ((hu f).restrict l).change_frame (g := g)
      (fun _ h => L.ne_zero h.1) (fun _ h => L.ne_zero h.2)
      (fun _ h => L.ratio h.1 h.2)
    rw [← ddbar_restr, ← ddbar_restr, ← eq, hv.unique ((hu g).restrict inf_le_right)]
  obtain ⟨η,hη⟩ := gluing (fun f => ddbar (u f)) (fun x _ => L.cover x) agree
  refine ⟨η, fun _ f hf => ⟨_, u f, hf, (hu f).deg, (hu f).eq, ?_⟩⟩

  exact ((restr_eq_iff _).mpr (fun x => hη f x trivial)).symm

private lemma smooth_section [T2Space X] (L : Frames X) (x : X) :
    ∃ s : X → ℂ, (∀ y g, L.frame g y → SmoothAt (s/g) y) ∧ ∀ᶠ z in 𝓝 x, s z ≠ 0 := by
  obtain ⟨f,hf⟩ := L.cover x
  obtain ⟨b,hb,ts,_,_,eq⟩ := exists_bump_compact (s := {x}) (t := L.dom f)
    isCompact_singleton (by rw [nhdsSet_singleton]; exact L.persist hf)
  rw [nhdsSet_singleton] at eq
  refine ⟨fun y => b y * f y, fun y g hg => ?_, ?_⟩
  · by_cases h : y ∈ tsupport b
    · convert (hb y).ofReal.mul (L.ratio (ts h) hg).smoothAt using 1
      funext z; simp [mul_div_assoc]

    · refine (regAt_const (c := (0 : ℂ))).congr ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp h] with z hz
      simp [hz]
  · filter_upwards [L.persist hf, eq] with z hz e
    simpa [e] using L.ne_zero hz

public lemma Frames.metric [T2Space X] [CompactSpace X] (L : Frames X) :
    ∃ η, Curvature η ∧ L.HasMetric η := by
  choose s hs hn using smooth_section L
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover (fun i => {x | s i x ≠ 0})
    (fun x _ => hn x)
  let φ x := Real.log (∑ i ∈ t, ‖s i x‖ ^ 2)
  suffices ∃ η, L.Represents φ η by
    obtain ⟨η,h⟩ := this
    exact ⟨η, h.curvature, φ, h⟩
  refine gluing_potential L fun f => ?_
  let r x := ∑ i ∈ t, ‖(s i/f) x‖ ^ 2
  have rr x (hx : x ∈ L.dom f) : 0 < r x ∧ Real.log (r x) = φ x - lns (f x) := by
    obtain ⟨i,hi,h⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    have pos : 0 < ∑ i ∈ t, ‖s i x‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,hi,pow_pos (norm_pos_iff.mpr h) _⟩
    have hf := pow_pos (norm_pos_iff.mpr (L.ne_zero hx)) 2
    simp only [r, Pi.div_apply, norm_div, div_pow, ← Finset.sum_div]
    exact ⟨div_pos pos hf, Real.log_div pos.ne' hf.ne'⟩
  have smooth : SmoothOn (fun x => (Real.log (r x) : ℂ)) (L.dom f) := fun x hx =>
    rlogAt (f := r) (RegAt.sum fun i _ => sqnormAt (hs i x f hx)) (rr x hx).1.ne'
  exact ⟨ofFun _ smooth, hasDeg_ofFun _, fun x hx => by rw [value_ofFun hx, (rr x hx).2]⟩

end

/-! ### Normalized Fubini–Study -/

namespace FS

open FubiniStudy AlgebraicGeometry.PSpace

variable {ι : Type} [Fintype ι]

omit [Fintype ι] in
private lemma hol_z (i j : ι) : HolOn (fun x : CP ι => normVec i x j) (U i) :=
  fun _ hx => (CP.regAt_normVec hx).apply j

private lemma chart_potential (i : ι) :
    ∃ u : Form (CP ι) (U i),
      u.HasDeg 0 ∧ Conn (z i) (del u) ∧
      ∀ x ∈ U i, u.value x = ↑(Real.log (∑ j, ‖normVec i x j‖ ^ 2)) := by
  let r (x : CP ι) := ∑ j, ‖normVec i x j‖ ^ 2
  have pos x (hx : x ∈ U i) : 0 < r x :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
      by rw [InChart.normVec_self hx, norm_one]; exact pow_pos one_pos _⟩
  have smooth : SmoothOn (fun x => (Real.log (r x) : ℂ)) (U i) := fun x hx =>
    rlogAt (f := r) (RegAt.sum fun j _ => sqnormAt (hol_z i j hx).smoothAt) (pos x hx).ne'
  let u := ofFun _ smooth
  have du : u.HasDeg 0 := hasDeg_ofFun _
  refine ⟨u, du, ?_, fun _ hx => value_ofFun hx⟩
  have eq : normSq (z i) = expForm u := by
    refine (deg_norm (deg_z i)).ext (deg_expForm _) fun x hx => ?_
    rw [value_expForm _ hx, value_ofFun hx, ← Complex.ofReal_exp, Real.exp_log (pos x hx),
      normSq, value_sum]
    unfold r
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      erw [value_mul, value_bar, z, value_ofFun hx, mul_comm,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
  refine ⟨deg_z i, eq.symm ▸ unit_expForm u, ?_⟩
  rw [eq, ← del_expForm du, ← eq, normSq, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [del_mul, del_bar, (deg_z i j).bar.sign_eq, zpow_zero, one_smul,
    z, dbar_ofFun (hol_z i j), del_ofFun (hol_z i j), map_zero, zero_mul, zero_add]

open scoped ComplexOrder in
private lemma exists_form :
    ∃ ω : KForm (CP ι), ∀ i : ι, ∃ u : Form (CP ι) (U i),
      u.HasDeg 0 ∧ ddbar u = restr le_top ω.form ∧
      ∀ x ∈ U i, u.value x = ↑(Real.log (∑ j, ‖normVec i x j‖ ^ 2)) := by
  classical
  choose u du hu eq using (chart_potential (ι := ι))
  let c := (2 * Real.pi : ℂ)⁻¹
  have dc i : ddbar (u i) = c • (-Complex.I) • d (del (u i)) := by
    rw [ddbar, ← del_add_dbar (del _), del_del, zero_add, dbar_del, smul_neg, neg_smul,
      neg_neg, smul_smul, div_eq_inv_mul]
  obtain ⟨η,h⟩ := gluing (U := ⊤) (fun i => ddbar (u i)) (fun x _ => exists_inChart x)
    (fun i j x _ hi hj => by
      rw [dc, dc]
      exact ((agreement i j (hu i) (hu j) x hi hj).smul _).smul _)
  have e i : restr le_top η = ddbar (u i) :=
    (restr_eq_iff _).mpr (fun x => h i x trivial)
  refine ⟨⟨η, ?_, ?_⟩, fun i => ⟨u i, du i, (e i).symm, eq i⟩⟩
  · refine ext_of_eqAt (fun x _ => ?_)
    obtain ⟨i, hi⟩ := exists_inChart x
    refine (restr_eq_restr (le_top (a := U i)) le_top).mp ?_ x hi
    rw [← d_restr, e, ddbar_d, map_zero]
  · intro n g y hy
    obtain ⟨i,hi⟩ := exists_inChart (g.symm y)
    rw [(h i _ trivial hi).eval, dc i, eval_smul]
    have pos : 0 < c := inv_pos.mpr (mul_pos zero_lt_two ⟨Real.pi_pos, rfl⟩)
    exact (positive_of_chart (g.symm.holIsoAt hy).holImmersionAt (CP.chart i) hi
      (positive_chart i (hu i) _ ((CP.chart i).map_source hi))).smul _ pos

omit [CManifold X] [Fintype ι] in
private lemma isolates [Finite ι] (g : X → CP ι) (inj : Function.Injective g)
    (H : Frames X) (s : ι → X → ℂ) (hs : ∀ i, H.IsSection (s i))
    (rep : ∀ x, Rep (g x) (fun i => s i x)) :
    H.Isolates := by
  intro x
  obtain ⟨i,hx⟩ := exists_inChart (g x)
  let c := normVec i (g x)
  refine ⟨ι, inferInstance, fun j y => s j y - s i y * c j, ?_, ?_⟩
  · intro j y f hf
    refine ((hs j y f hf).sub ((hs i y f hf).mul (regAt_const (c := c j)))).congr ?_
    exact Eventually.of_forall fun z => by simp [sub_div, mul_div_right_comm]
  · intro y
    simp only [sub_eq_zero]
    constructor
    · intro eq
      obtain ⟨j,hj⟩ := exists_inChart (g y)
      have ne : s i y ≠ 0 := left_ne_zero_of_mul (by
        rw [← eq j]; exact ((rep y).inChart_iff.mp hj).ne_zero)
      have hy := (rep y).inChart_iff.mpr (isUnit_iff_ne_zero.mpr ne)
      apply inj
      apply hy.rep.unique
      have e : normVec i (g y) = normVec i (g x) := funext fun k =>
        mul_left_cancel₀ ne (((rep y).mul_normVec hy k).trans (eq k))
      exact e.symm ▸ hx.rep
    · rintro rfl j
      exact ((rep y).mul_normVec hx j).symm

omit [Fintype ι] in
public lemma reference [Finite ι] : ∃ ω : KForm (CP ι), FS ω := by
  let := Fintype.ofFinite ι
  obtain ⟨ω,hω⟩ := exists_form (ι := ι)
  refine ⟨ω, ?_⟩
  intro Y _ _ _ g hg inj H s hs rep
  let φ y := Real.log (∑ j, ‖s j y‖ ^ 2)
  refine ⟨isolates g inj H s hs rep, φ, ?_⟩
  intro x f hx
  obtain ⟨i,hi⟩ := exists_inChart (g x)
  obtain ⟨u,du,dd,val⟩ := hω i
  have ct : Continuous g := continuous_iff_continuousAt.mpr fun x => (hg.holAt x).continuousAt
  let V : Opens Y := H.dom f ⊓ ⟨_, (U i).isOpen.preimage ct⟩
  have hol : HolOn g V := fun y _ => hg.holAt y
  have m : Set.MapsTo g V (U i) := fun _ h => h.2
  have ne y (hy : y ∈ V) : s i y ≠ 0 := ((rep y).inChart_iff.mp hy.2).ne_zero
  have p : Potential φ (s i) (pull g hol.smoothOn m u) := by
    refine ⟨du.pull _ _, fun y hy => ?_⟩
    rw [value_pull _ hy, val _ (m hy)]
    unfold φ lns
    have pos : 0 < ∑ j, ‖normVec i (g y) j‖ ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i, Finset.mem_univ _,
        by rw [InChart.normVec_self hy.2, norm_one]; exact pow_pos one_pos _⟩
    have eq : ‖s i y‖ ^ 2 * (∑ j, ‖normVec i (g y) j‖ ^ 2) = ∑ j, ‖s j y‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [← mul_pow, ← norm_mul]
        exact congrArg (fun z => ‖z‖ ^ 2) ((rep y).mul_normVec hy.2 j)
    rw [← eq, Real.log_mul (pow_ne_zero _ (norm_ne_zero_iff.mpr (ne y hy))) pos.ne',
      add_sub_cancel_left]
  obtain ⟨v,dv,e⟩ := p.change_frame ne (fun _ h => H.ne_zero h.1)
    (fun _ h => hs i _ _ h.1)
  refine ⟨V, v, ⟨hx,hi⟩, dv.deg, dv.eq, e.trans ?_⟩
  rw [ddbar, dbar_pull hol, del_pull hol, ← map_smul, ← ddbar, dd, pull_restr]
  dsimp only [KForm.pull, pullGlobal]
  erw [restr_pull]

end FS

omit [CManifold X] in
@[expose] public def Frames.tensor (L M : Frames X) : Frames X where
  frame a x := ∃ f g, L.frame f x ∧ M.frame g x ∧ a = f*g
  cover x := by
    obtain ⟨f,hf⟩ := L.cover x
    obtain ⟨g,hg⟩ := M.cover x
    exact ⟨_, f, g, hf, hg, rfl⟩
  ne_zero := by
    rintro _ _ ⟨_,_,hf,hg,rfl⟩
    exact mul_ne_zero (L.ne_zero hf) (M.ne_zero hg)
  persist := by
    rintro _ _ ⟨f,g,hf,hg,rfl⟩
    exact ((L.persist hf).and (M.persist hg)).mono fun _ h => ⟨f, g, h.1, h.2, rfl⟩
  ratio := by
    rintro _ _ _ ⟨_,_,hf,hg,rfl⟩ ⟨_,_,hf',hg',rfl⟩
    refine ((L.ratio hf hf').mul (M.ratio hg hg')).congr (Eventually.of_forall fun _ => ?_)
    exact div_mul_div_comm ..

@[expose] public def Frames.zpow (L : Frames X) (k : ℤ) : Frames X where
  frame a x := ∃ f, L.frame f x ∧ a = (fun y => f y ^ k)
  cover x := by
    obtain ⟨f,hf⟩ := L.cover x
    exact ⟨_, f, hf, rfl⟩
  ne_zero := by rintro _ _ ⟨_,hf,rfl⟩; exact zpow_ne_zero _ (L.ne_zero hf)
  persist := by rintro _ _ ⟨f,hf,rfl⟩; exact (L.persist hf).mono fun _ h => ⟨f,h,rfl⟩
  ratio := by
    rintro _ _ _ ⟨_,hf,rfl⟩ ⟨_,hg,rfl⟩
    cases k with
    | ofNat n =>
      refine ((L.ratio hf hg).pow n).congr (Eventually.of_forall fun _ => ?_)
      simp [div_pow]
    | negSucc n =>
      refine ((L.ratio hg hf).pow (n+1)).congr (Eventually.of_forall fun _ => ?_)
      simp [div_pow, zpow_negSucc]
      rw [div_eq_mul_inv, mul_comm]

variable {φ : X → ℝ} {L M : Frames X} {η ζ : Form X}

public lemma Frames.Represents.local_on {U : Opens X} (h : L.Represents φ η)
    {f} (hf : ∀ x ∈ U, L.frame f x) :
    ∃ u : Form X U, Potential φ f u ∧ ddbar u = restr le_top η := by
  have sm : SmoothOn (fun x => (↑(φ x - lns (f x)) : ℂ)) U := by
    intro x hx
    obtain ⟨_,u,hx',_,e,-⟩ := h _ _ (hf x hx)
    exact (u.smoothOn_value hx').congr ((Opens.isOpen _ |>.eventually_mem hx').mono e)
  have p : Potential φ f (ofFun _ sm) := ⟨hasDeg_ofFun _, fun _ => value_ofFun⟩
  refine ⟨_, p, ext_of_eqAt fun x hx => ?_⟩
  obtain ⟨V,u,hx',du,e,c⟩ := h _ _ (hf x hx)
  have v : U ⊓ V ≤ U := inf_le_left
  refine (restr_eq_restr v v).mp ?_ x ⟨hx,hx'⟩
  rw [← ddbar_restr, (p.restrict v).unique (Potential.restrict ⟨du,e⟩ inf_le_right),
    ddbar_restr, c, restr_restr, restr_restr]

public lemma Frames.HasMetric.tensor (h : L.HasMetric η) (h' : M.HasMetric ζ) :
    (L.tensor M).HasMetric (η + ζ) := by
  obtain ⟨φ,h⟩ := h
  obtain ⟨ψ,h'⟩ := h'
  refine ⟨φ + ψ, ?_⟩
  rintro x _ ⟨f,g,hf,hg,rfl⟩
  let U := L.dom f ⊓ M.dom g
  obtain ⟨u,hu,du⟩ := h.local_on (U := U) (fun _ h => h.1)
  obtain ⟨v,hv,dv⟩ := h'.local_on (U := U) (fun _ h => h.2)
  refine ⟨U, u + v, ⟨hf,hg⟩, hu.deg.add hv.deg, fun y hy => ?_,
    by rw [ddbar_add, du, dv, map_add]⟩
  rw [value_add, hu.eq _ hy, hv.eq _ hy, ← Complex.ofReal_add, Pi.add_apply, Pi.mul_apply,
    ← lns, lns_mul (L.ne_zero hy.1) (M.ne_zero hy.2), add_sub_add_comm]

public lemma Frames.HasMetric.zpow (h : L.HasMetric η) (k : ℤ) :
    (L.zpow k).HasMetric ((k : ℂ) • η) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨fun x => k * φ x, ?_⟩
  rintro x _ ⟨f,hf,rfl⟩
  obtain ⟨U,u,hx,d,e,c⟩ := h _ _ hf
  refine ⟨U, (k : ℂ) • u, hx, d.smul _, fun y hy => ?_, ?_⟩
  · dsimp only
    rw [value_smul, e y hy, norm_zpow, sq, sq, ← mul_zpow, Real.log_zpow, ← sq, ← mul_sub,
      Complex.ofReal_mul, Complex.ofReal_intCast]
  · rw [map_smul, ← c, ddbar, ddbar, map_smul, map_smul, smul_comm]

public lemma Frames.HasMetric.shift (h : L.HasMetric η)
    {v : Form X} (dv : v.HasDeg 0) (r : bar v = v) :
    L.HasMetric (η + ddbar v) := by
  obtain ⟨φ,h⟩ := h
  refine ⟨fun x => φ x + (v.value x).re, fun x f hf => ?_⟩
  obtain ⟨U,u,hx,d,e,c⟩ := h _ _ hf
  refine ⟨U, u + restr le_top v, hx, d.add (dv.restr _), fun y hy => ?_,
    by rw [ddbar_add, c, ddbar_restr, map_add]⟩
  have real : ((v.value y).re : ℂ) = v.value y :=
    Complex.conj_eq_iff_re.mp (by rw [← value_bar, r])
  rw [value_add, value_restr _ _ hy, e _ hy, add_sub_right_comm,
    Complex.ofReal_add, real]

end OAI.NumberTheory.Transcendence.PeriodRelations.Kodaira
