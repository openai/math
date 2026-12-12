module

public import OAI.NumberTheory.Transcendence.Geo.Kahler.GlobalStar
public import OAI.NumberTheory.Transcendence.Geo.An.CP
public import OAI.NumberTheory.Transcendence.Geo.An.Immersion

/-!
# Fubini–Study form

For local homogeneous coordinates z, use the connection A characterized
by horizontality: θ = dz - z A is orthogonal to z. This makes curvature and
positivity computations short. Our normalization for the Fubini–Study
form is -i dA. (No absolute normalization needed; later we choose
a positive multiple having rational class.)
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic.Kahler

open Set Filter Topology Form
open TopologicalSpace (Opens)
open scoped ComplexConjugate ComplexOrder

variable {X : Type*} [TopologicalSpace X] [Plots X]

/-- Positivity input at plots that are holomorphic immersions. -/
public lemma positive_of_chart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E] [Plots E] [IsHolModel E]
    {n : ℕ} {p : Cn n → X} {x : Cn n} (hp : HolImmersionAt p x)
    (e : Chart X E) (hx : p x ∈ e.source)
    {U : Opens X} {α : Form X U}
    (h : Positive (α.eval e.symm (e (p x)))) :
    Positive (α.eval p x) := by
  rw [eval_of_chart α e hx hp.holAt.smoothAt]
  have hi := (e.holIsoAt hx).holImmersionAt.comp hp
  refine h.pull_of_injective _ ?_ ?_
  · have : FiniteDimensional ℂ E := .of_restrictScalars_finite ℝ _ _
    intro v
    rw [(hi.holAt.analyticAt.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv,
      J_apply, J_apply]
    exact map_smul (fderiv ℂ (e ∘ p) x) _ _
  · obtain ⟨g,hg,eq⟩ := hi.exists_retract
    have hc := (hg.differentiableAt.hasFDerivAt.comp x hi.holAt.differentiableAt.hasFDerivAt).unique
      ((hasFDerivAt_id x).congr_of_eventuallyEq eq)
    exact Function.LeftInverse.injective (fun v => DFunLike.congr_fun hc v)

@[expose] public def KForm.pull {Y : Type*} [TopologicalSpace Y] [Plots Y] [CManifold Y]
    (τ : KForm Y) (f : X → Y) (hf : HolImmersion f) : KForm X where
  form := pullGlobal f (fun x => (hf.holAt x).smoothAt) τ.form
  closed := (d_pull _).trans (by rw [τ.closed, map_zero])
  positive e y hy := by
    rw [eval_pullGlobal (e.symm.smoothAt hy)]
    obtain ⟨n,g,hg⟩ := CManifold.exists_dim ((f ∘ e.symm) y)
    exact positive_of_chart ((hf _).comp (e.symm.holIsoAt hy).holImmersionAt)
      g hg (τ.positive g (g.map_source hg))

namespace FubiniStudy


variable {ι : Type} [Fintype ι]

section
variable {U V : Opens X}

private def normSq (z : ι → Form X U) := ∑ i, bar (z i) * z i

private def θ (z : ι → Form X U) (A : Form X U) (i : ι) := d (z i) - z i * A

private structure Conn (z : ι → Form X U) (A : Form X U) : Prop where
  deg_z : ∀ i, (z i).HasDeg 0
  unit : IsUnit (normSq z)
  eq : normSq z * A = ∑ i, bar (z i) * d (z i)

variable {z z' : ι → Form X U} {A A' : Form X U}

private lemma deg_norm (hz : ∀ i, (z i).HasDeg 0) : (normSq z).HasDeg 0 :=
  hasDeg_sum (fun i _ => (hz i).bar.mul (hz i))

namespace Conn
variable (h : Conn z A)
include h

private lemma restrict (le : V ≤ U) :
    Conn (fun i => restr le (z i)) (restr le A) := by
  have n : normSq (fun i => restr le (z i)) = restr le (normSq z) := by
    simp only [normSq, bar_restr, map_sum, map_mul]
  exact ⟨fun i => (h.deg_z i).restr le,
    n.symm ▸ h.unit.map (restr le),
    by rw [n, ← map_mul, h.eq]; simp only [map_sum, map_mul, bar_restr, d_restr]⟩

private lemma deg : A.HasDeg 1 := by
  have d1 : (normSq z * A).HasDeg 1 := by
    rw [h.eq]
    exact hasDeg_sum (fun i _ => (h.deg_z i).bar.mul (h.deg_z i).d)
  have e := d1.proj_self
  rw [(deg_norm h.deg_z).proj_mul_right, sub_zero] at e
  exact proj_eq_self_iff.mp (h.unit.mul_left_cancel e)

private lemma orth : ∑ i, bar (z i) * θ z A i = 0 := by
  simp only [θ, mul_sub, Finset.sum_sub_distrib, ← mul_assoc, ← Finset.sum_mul]
  exact sub_eq_zero.mpr h.eq.symm

private lemma dθ (i) : d (θ z A i) = -(θ z A i * A + z i * d A) := by
  rw [θ, map_sub, d_d, d_mul, (h.deg_z i).sign_eq, zpow_zero, one_smul, zero_sub,
    sub_mul, mul_assoc, h.deg.mul_self_odd odd_one, mul_zero, sub_zero]

private lemma curvature :
    normSq z * d A = ∑ i, bar (θ z A i) * θ z A i := by
  have term i :
      d (bar (z i) * θ z A i) =
        (bar (θ z A i) * θ z A i + bar A * (bar (z i) * θ z A i)) -
          ((bar (z i) * θ z A i) * A + (bar (z i) * z i) * d A) := by
    have dbar : d (bar (z i)) = bar (θ z A i) + bar A * bar (z i) := by
      rw [d_bar, θ, map_sub, map_mul, (h.deg_z i).bar.comm_zero, sub_add_cancel]
    rw [d_mul, dbar, add_mul, (h.deg_z i).bar.sign_eq, zpow_zero, one_smul, h.dθ,
      mul_neg, mul_add]
    simp only [mul_assoc, sub_eq_add_neg]
  have H := congrArg d h.orth
  rw [map_sum] at H
  simp only [map_zero, term, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, ← Finset.sum_mul, h.orth, zero_mul, mul_zero, zero_add, add_zero] at H
  exact (sub_eq_zero.mp H).symm

private lemma curvature_eq (h' : Conn z' A') {g : Form X U} (hg : g.HasDeg 0) (hu : IsUnit g)
    (hz : ∀ i, z' i = g * z i) : d A' = d A := by
  let B := A' - A
  let T := d g - g * B
  have term i : bar (z i) * θ z' A' i =
      bar (z i) * z i * T + g * (bar (z i) * θ z A i) := by
    have aux : θ z' A' i = z i * T + g * θ z A i := by
      rw [θ, θ, hz, d_mul, hg.sign_eq, zpow_zero, one_smul, ← (h.deg_z i).comm_zero]
      dsimp only [T, B]
      rw [mul_sub (z i), ← mul_assoc, (h.deg_z i).comm_zero g]
      simp only [mul_sub, mul_assoc]
      abel
    rw [aux, mul_add, ← mul_assoc, ← mul_assoc, ← hg.comm_zero, mul_assoc g]
  have uv : IsUnit (bar g) := hu.map bar
  have ht : T = 0 := by
    apply h.unit.mul_left_cancel
    apply uv.mul_left_cancel
    have hs := h'.orth
    have hzb i : bar (z' i) = bar g * bar (z i) := by rw [hz,map_mul]
    simp_rw [hzb, mul_assoc (bar g), ← Finset.mul_sum, term] at hs
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, h.orth, mul_zero, add_zero, ← Finset.sum_mul] at hs
    rwa [mul_zero, mul_zero]
  have hd := sub_eq_zero.mp ht
  have hh := congrArg d hd
  have hb : B.HasDeg 1 := h'.deg.sub h.deg
  rw [d_d, d_mul, hd, mul_assoc, hb.mul_self_odd odd_one, mul_zero, zero_add,
    hg.sign_eq, zpow_zero, one_smul] at hh
  rw [← sub_eq_zero, ← map_sub]
  exact hu.mul_left_cancel (hh.symm.trans (mul_zero _).symm)

end Conn

private lemma value_norm_pos (hi : ∃ i, z i = 1) {x : X} (hx : x ∈ U) :
    0 < (normSq z).value x := by
  obtain ⟨i,hi⟩ := hi
  simp only [normSq, value_sum, value_mul, value_bar]
  exact Finset.sum_pos' (fun j _ => by rw [mul_comm, Complex.mul_conj]; exact ⟨Complex.normSq_nonneg _,rfl⟩)
    ⟨i, Finset.mem_univ _, by rw [hi,value_one hx,map_one,one_mul]; exact one_pos⟩

private lemma exists_conn [CManifold X] (hz : ∀ i, (z i).HasDeg 0) (hi : ∃ i, z i = 1) :
    ∃ A, Conn z A := by
  have hu : IsUnit (normSq z) := by
    rw [← (deg_norm hz).ofFun_value]
    exact isUnit_ofFun _ fun _ hx => (value_norm_pos hi hx).ne'
  exact ⟨(↑(hu.unit⁻¹) : Form X U) * ∑ i, bar (z i) * d (z i), hz, hu,
    Units.mul_inv_cancel_left hu.unit _⟩

open Complex (I)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [FiniteDimensional ℝ E]

omit [NormedSpace ℂ E] in
private lemma eval_cov (v : Fin 1 → E) (ℓ : Cov E) :
    Ext.eval v (Ext.ι ℓ) = ℓ (v 0) := by
  rw [Ext.eval_succ]; simp

omit [NormedSpace ℂ E] in
private lemma eval_product {a : Ext E} (ha : a.HasDeg 1) (b : Ext E) (v w : E) :
    Ext.eval ![v,w] (a * b) =
      Ext.eval ![v] a * Ext.eval ![w] b - Ext.eval ![w] a * Ext.eval ![v] b := by
  obtain ⟨ℓ,rfl⟩ := ha.exists_ι
  rw [Ext.eval_ι_mul, eval_cov, eval_cov, Fin.sum_univ_two]
  have h (c : Fin 1 → E) : c = ![c 0] := by ext i; fin_cases i; rfl
  rw [h (fun j => ![v,w] ((0 : Fin 2).succAbove j)),
    h (fun j => ![v,w] ((1 : Fin 2).succAbove j))]
  simp [sub_eq_add_neg]

private lemma positive_sum (t : ι → Ext E) (ht : ∀ i, (t i).HasDeg 1)
    (hw : ∀ i, weil (t i) = I • t i)
    (detect : ∀ v, (∀ i, Ext.eval ![v] (t i) = 0) → v = 0) :
    Positive ((-I) • ∑ i, Ext.bar (t i) * t i) := by
  rw [Finset.smul_sum]
  constructor
  · exact Ext.hasDeg_sum (fun i _ => ((ht i).bar.mul (ht i)).smul _)
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Ext.bar_smul, map_mul, Ext.bar_bar, (ht i).comm (ht i).bar, smul_smul]
    simp
  · rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_mul, hw, weil_def, ← Ext.bar_pull, ← weil_def, hw, Ext.bar_smul,
      smul_mul_assoc, mul_smul_comm]
    simp [smul_smul]
  intro v hv
  have term i : Ext.eval ![v,J v] ((-I) • (Ext.bar (t i) * t i)) =
      2 * (Complex.normSq (Ext.eval ![v] (t i)) : ℂ) := by
    have h := congrArg (Ext.eval ![v]) (hw i)
    rw [weil_def, Ext.eval_pull, map_smul, smul_eq_mul,
      show (fun j => J (![v] j)) = ![J v] by ext j; fin_cases j; rfl] at h
    rw [map_smul, smul_eq_mul, eval_product (ht i).bar, Ext.eval_bar, Ext.eval_bar, h,
      map_mul, Complex.conj_I, ← Complex.mul_conj]
    linear_combination -2 * (Ext.eval ![v] (t i)) * conj (Ext.eval ![v] (t i)) * Complex.I_mul_I
  rw [map_sum]
  simp_rw [term]
  obtain ⟨i,hi⟩ := not_forall.mp (mt (detect v) hv)
  exact Finset.sum_pos'
    (fun _ _ => mul_nonneg zero_le_two ⟨Complex.normSq_nonneg _, rfl⟩)
    ⟨i, Finset.mem_univ _, mul_pos zero_lt_two ⟨Complex.normSq_pos.mpr hi,rfl⟩⟩

variable [Plots E] [IsSmoothModel E]

private lemma Conn.positive (h : Conn z A) (hi : ∃ i, z i = 1)
    {p : E → X} {x : E} (hp : Tests U p x)
    (hw : ∀ j, weil ((d (z j)).eval p x) = I • (d (z j)).eval p x)
    (detect : ∀ v : E, (∀ j, Ext.eval ![v] ((d (z j)).eval p x) = 0) → v = 0) :
    Positive (((-I) • d A).eval p x) := by
  let r := (normSq z).value (p x)
  have hr : 0 < r := value_norm_pos hi hp.mem
  have ev {a : Form X U} (ha : a.HasDeg 0) (b : Form X U) :
      (a * b).eval p x = a.value (p x) • b.eval p x := by
    rw [eval_mul, ha.eval_deg_zero hp.smoothAt, Algebra.smul_def]
  have wa : weil (A.eval p x) = I • A.eval p x := by
    apply smul_right_injective _ hr.ne'
    dsimp only [r]
    rw [← map_smul, smul_comm _ I, ← ev (deg_norm h.deg_z), h.eq, eval_sum,
      map_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [ev (h.deg_z j).bar, map_smul, hw, smul_comm I]
  suffices H : Positive (r • (((-I) • d A).eval p x)) by
    simpa only [inv_smul_smul₀ hr.ne'] using H.smul _ (inv_pos.mpr hr)
  dsimp only [r]
  rw [eval_smul, smul_comm, ← ev (deg_norm h.deg_z), h.curvature, eval_sum]
  simp only [eval_mul, eval_bar]
  apply positive_sum
  · exact fun i => ((h.deg_z i).d.sub ((h.deg_z i).mul h.deg)).eval _ _
  · intro i
    rw [θ, eval_sub, ev (h.deg_z i), map_sub, hw, map_smul, wa, smul_comm, smul_sub]
  intro v hv
  obtain ⟨i,hi⟩ := hi
  have hz := hv i
  rw [θ, hi, d_one, one_mul, zero_sub, eval_neg, map_neg, neg_eq_zero] at hz
  refine detect v fun j => ?_
  have hj := hv j
  rwa [θ, eval_sub, ev (h.deg_z j), map_sub, map_smul, hz, smul_zero, sub_zero] at hj

end

/-! ### Apply to standard charts -/

open AlgebraicGeometry.PSpace
open Complex (I)

private def U (i : ι) : Opens (CP ι) := (CP.chart i).openSource

private def z (i j : ι) : Form (CP ι) (U i) :=
  ofFun (fun x => normVec i x j) (fun _ hx => (CP.regAt_normVec hx).apply j)

omit [Fintype ι] in
private lemma deg_z (i j : ι) : (z i j).HasDeg 0 := hasDeg_ofFun _

omit [Fintype ι] in
private lemma z_one (i : ι) : z i i = 1 :=
  ofFun_eq_iff.mpr ⟨hasDeg_one, fun _ hx =>
    (InChart.normVec_self hx).trans (value_one hx).symm⟩

private lemma agreement (i j : ι) {A B} (hi : Conn (z i) A) (hj : Conn (z j) B)
    (x : CP ι) (xi : x ∈ U i) (xj : x ∈ U j) :
    (d A).EqAt (d B) x := by
  have l : U i ⊓ U j ≤ U i := inf_le_left
  have r : U i ⊓ U j ≤ U j := inf_le_right
  let g := restr r (z j i)
  have hu : IsUnit g := by
    unfold g z
    erw [restr_ofFun]
    exact isUnit_ofFun _ fun y hy =>
      ((InChart.rep hy.2).inChart_iff.mp hy.1).ne_zero
  refine (restr_eq_restr l r).mp ?_ x ⟨xi,xj⟩
  rw [← d_restr, ← d_restr]
  symm
  refine (hi.restrict l).curvature_eq (hj.restrict r) ((deg_z j i).restr r) hu ?_
  intro k
  refine ((deg_z j k).restr r).ext (((deg_z j i).restr r).mul ((deg_z i k).restr l)) ?_
  intro y hy
  rw [value_mul, value_restr _ _ hy, value_restr _ _ hy, value_restr _ _ hy]
  unfold z
  erw [value_ofFun hy.2, value_ofFun hy.2, value_ofFun hy.1]
  exact ((InChart.rep hy.2).mul_normVec hy.1 k).symm

open Classical in
private lemma positive_chart (i : ι) {A} (hi : Conn (z i) A) (y)
    (hy : y ∈ (CP.chart i).target) :
    Positive (((-I) • d A).eval (CP.chart i).symm y) := by
  let e := CP.chart i
  have ht : Tests (U i) e.symm y := ⟨e.symm.smoothAt hy, e.map_target hy⟩
  let π (j : {j // j ≠ i}) : Cov ({j // j ≠ i} → ℂ) := ContinuousLinearMap.proj j
  have dz (j : {j // j ≠ i}) : (d (z i j)).eval e.symm y = Ext.ι (π j) := by
    have eq : ((fun x => normVec i x j) ∘ e.symm) =ᶠ[𝓝 y] π j :=
      (e.eventually_right_inv hy).mono fun _ h => congrFun h j
    erw [z, eval_d_ofFun ht, eq.fderiv_eq, (π j).fderiv]
  refine hi.positive ⟨i,z_one i⟩ ht ?_ ?_
  · intro j
    by_cases h : j = i
    · rw [h, z_one, d_one, eval_zero, smul_zero, map_zero]
    · rw [dz ⟨j,h⟩, weil_def, Ext.pull_ι, ← map_smul]
      congr 1
      exact ContinuousLinearMap.ext fun v => by rw [ContinuousLinearMap.comp_apply, J_apply]; rfl
  · intro v hv
    funext j
    have := hv j
    rw [dz j, eval_cov] at this
    exact this

private theorem exists_kform : Nonempty (KForm (CP ι)) := by
  classical
  choose A hA using fun i : ι => exists_conn (deg_z i) ⟨i,z_one i⟩
  let a (i) := (-I) • d (A i)
  obtain ⟨α,hα⟩ := gluing (U := ⊤) a (fun x _ => exists_inChart x)
    (fun i j x _ xi xj => (agreement i j (hA i) (hA j) x xi xj).smul _)
  refine ⟨⟨α,?_,?_⟩⟩
  · refine ext_of_eqAt fun x _ => ?_
    obtain ⟨i,xi⟩ := exists_inChart x
    have hd := eqAt_d
      (((U i).isOpen.eventually_mem xi).mono (fun y => hα i y trivial)) trivial xi
    have hz : d (a i) = 0 := by unfold a; rw [map_smul, d_d, smul_zero]
    rw [hz] at hd
    exact hd.trans eqAt_zero
  · intro n g y hy
    obtain ⟨i,xi⟩ := exists_inChart (g.symm y)
    rw [(hα i _ trivial xi).eval]
    exact positive_of_chart (g.symm.holIsoAt hy).holImmersionAt (CP.chart i) xi
      (positive_chart i (hA i) _ ((CP.chart i).map_source xi))

end FubiniStudy

/-- A Kähler form on projective space, chosen arbitrarily (existence
via the Fubini–Study construction). -/
public def projectiveForm (ι : Type) [Finite ι] : KForm (CP ι) :=
  letI := Fintype.ofFinite ι
  Classical.choice FubiniStudy.exists_kform

end OAI.NumberTheory.Transcendence.Analytic.Kahler
