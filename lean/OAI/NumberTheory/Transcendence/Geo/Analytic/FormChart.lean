module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormD
public import OAI.NumberTheory.Transcendence.Geo.Analytic.Chart

/-! # Smooth forms: models and charts

On model spaces a form amounts to a smooth function into `Ext`
(cf. `ofModel`). On complex manifolds a form amounts to such
data on all charts, transforming by pullback (cf. `ofChart`).
Coordinates on any chart `e` are given by `α.eval e.symm`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

@[no_expose] instance : Plots (Ext E) := Plots.ofComplex _
instance : IsHolModel (Ext E) := isHolModel_ofComplex _

end

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Plots F] [IsSmoothModel F]
  {U U' : Opens X} {V : Opens Y} {x : X} {k : Reg}

namespace RegChart
variable (e : RegChart k X Y)

@[expose] def openSource : Opens X := ⟨e.source, e.open_source⟩
@[expose] def openTarget : Opens Y := ⟨e.target, e.open_target⟩

@[simp] theorem coe_openSource : (e.openSource : Set X) = e.source := rfl
@[simp] theorem coe_openTarget : (e.openTarget : Set Y) = e.target := rfl
@[simp] theorem mem_openSource : x ∈ e.openSource ↔ x ∈ e.source := Iff.rfl
@[simp] theorem mem_openTarget {y} : y ∈ e.openTarget ↔ y ∈ e.target := Iff.rfl

@[simp] theorem symm_openSource : e.symm.openSource = e.openTarget := rfl
@[simp] theorem symm_openTarget : e.symm.openTarget = e.openSource := rfl

/-- Image of the intersection with chart domain. -/
@[expose] def imageOpen (U : Opens X) : Opens Y :=
  ⟨e.target ∩ e.symm ⁻¹' U,
    e.symm.regOn.continuousOn.isOpen_inter_preimage e.open_target U.isOpen⟩

theorem mem_imageOpen {y} : y ∈ e.imageOpen U ↔ y ∈ e.target ∧ e.symm y ∈ U := Iff.rfl

theorem mapsTo_imageOpen (hx : x ∈ e.source) (h : x ∈ U) : e x ∈ e.imageOpen U :=
  ⟨e.map_source hx, show e.symm (e x) ∈ U from (e.left_inv hx).symm ▸ h⟩

theorem tests_imageOpen {y} (hy : y ∈ e.imageOpen U) : Tests U e.symm y :=
  ⟨e.symm.smoothAt hy.1, hy.2⟩

theorem tests_symm (hx : x ∈ e.source) (h : x ∈ U) : Tests U e.symm (e x) :=
  e.tests_imageOpen (e.mapsTo_imageOpen hx h)

@[simp] theorem imageOpen_top : e.imageOpen ⊤ = e.openTarget := by ext; simp [mem_imageOpen]

end RegChart

namespace Form

theorem smoothAt_eval (α : Form X U) {p : E → X} {t : E} (hp : Tests U p t) :
    SmoothAt (α.eval p) t :=
  smoothAt_iff.mpr (hp.eventually.mono fun _ h => α.contDiffAt_eval h)

/-! ## Model spaces -/

section
variable {D D' : Opens E} {t : E}

theorem smoothOn_eval_id (α : Form E D) : SmoothOn (α.eval id) D :=
  fun _ ht => α.smoothAt_eval (Tests.id ht)

theorem eval_model (α : Form E D) {p : F → E} {s} (hp : SmoothAt p s) :
    α.eval p s = Ext.pull (fderiv ℝ p s) (α.eval id (p s)) :=
  α.eval_comp' regAt_id hp

theorem eqAt_model {α : Form E D} {β : Form E D'} :
    α.EqAt β t ↔ α.eval id t = β.eval id t := by
  constructor
  · exact fun h => h.eval
  · rintro h _ _ _ rfl hp
    rw [α.eval_model hp, β.eval_model hp, h]

theorem ext_model {α β : Form E D} (h : ∀ y ∈ D, α.eval id y = β.eval id y) :
    α = β :=
  ext_of_eqAt fun y hy => eqAt_model.mpr (h y hy)

theorem hasDeg_of_model {α : Form E D} {n : ℤ}
    (h : ∀ y ∈ D, (α.eval id y).HasDeg n) : α.HasDeg n := by
  unfold HasDeg
  exact ext_model fun y hy => by rw [eval_scale, eval_smul]; exact h y hy

variable (a : E → Ext E) (ha : SmoothOn a D)

/-- Constructor in model spaces. -/
def ofModel : Form E D :=
  ofEval (fun _ q => Ext.pullback q a)
    { smooth := fun hp =>
        Ext.contDiffAt_pullback hp.smoothAt.contDiffAt (ha hp.mem).contDiffAt
      congr := fun _ he => by
        rw [Ext.pullback, Ext.pullback, he.fderiv_eq, he.self_of_nhds]
      comp := fun hp hg =>
        Ext.pullback_comp hp.smoothAt.differentiableAt hg.differentiableAt a }

variable {a ha}

theorem eval_ofModel {p : F → E} {s} (hp : Tests D p s) :
    (ofModel a ha).eval p s = Ext.pull (fderiv ℝ p s) (a (p s)) := by
  obtain ⟨_,q,g,hq,hg,rfl⟩ := hp.factor
  rw [eval_comp _ hq hg, ofModel, eval_ofEval _ _ hq]
  exact (Ext.pullback_comp hq.smoothAt.differentiableAt hg.differentiableAt a).symm

@[simp] theorem eval_id_ofModel (ht : t ∈ D) : (ofModel a ha).eval id t = a t := by
  rw [eval_ofModel (Tests.id ht)]
  simp

theorem ofModel_eval (α : Form E D) : ofModel (α.eval id) α.smoothOn_eval_id = α :=
  ext_model fun _ ht => eval_id_ofModel ht

theorem ofModel_eq_iff {α : Form E D} : ofModel a ha = α ↔ EqOn a (α.eval id) D :=
  ⟨by rintro rfl y hy; exact (eval_id_ofModel hy).symm,
   fun e => ext_model fun y hy => (eval_id_ofModel hy).trans (e hy)⟩

theorem smoothOn_d (ha : SmoothOn a D) : SmoothOn (Ext.d a) D := fun _ ht =>
  smoothAt_iff.mpr ((ha ht).eventually.mono fun _ h => Ext.contDiffAt_d h.contDiffAt)

theorem d_ofModel : d (ofModel a ha) = ofModel (Ext.d a) (smoothOn_d ha) := by
  refine ext_model fun t ht => ?_
  rw [eval_d _ (Tests.id ht), eval_id_ofModel ht]
  exact Ext.d_congr ((D.isOpen.eventually_mem ht).mono fun _ => eval_id_ofModel)

/-- Constant-coefficient forms. -/
def constModel (D : Opens E) : Ext E →ₐ[ℂ] Form E D where
  toFun c := ofModel (fun _ => c) regOn_const
  map_one' := ext_model fun _ h => by rw [eval_id_ofModel h, eval_one (Tests.id h)]
  map_mul' _ _ := ext_model fun _ h => by simp [h]
  map_zero' := ext_model fun _ h => by simp [h]
  map_add' _ _ := ext_model fun _ h => by simp [h]
  commutes' _ := ext_model fun _ h => by rw [eval_id_ofModel h, eval_algebraMap _ (Tests.id h)]

theorem eval_constModel (x : Ext E) {p : F → E} {s} (hp : Tests D p s) :
    (constModel D x).eval p s = Ext.pull (fderiv ℝ p s) x :=
  eval_ofModel (a := fun _ => x) (ha := regOn_const) hp

@[simp] theorem eval_id_constModel (x : Ext E) (ht : t ∈ D) :
    (constModel D x).eval id t = x := by
  rw [eval_constModel x (Tests.id ht)]; simp

@[simp] theorem d_constModel (x : Ext E) : d (constModel D x) = 0 := by
  change d (ofModel (fun _ => x) regOn_const) = _
  rw [d_ofModel, ofModel_eq_iff]
  intro _ _; simp

theorem hasDeg_constModel (D : Opens E) {x : Ext E} {n : ℤ} (h : x.HasDeg n) :
    (constModel D x).HasDeg n :=
  hasDeg_of_model fun _ ht => by rw [eval_id_constModel x ht]; exact h

end

/-! ## Charts -/

section
variable (α : Form X U) (e : RegChart k X E)

theorem smoothOn_chart : SmoothOn (α.eval e.symm) (e.imageOpen U) :=
  fun _ hy => α.smoothAt_eval (e.tests_imageOpen hy)

theorem eval_of_chart {p : F → X} {t} (hx : p t ∈ e.source) (hp : SmoothAt p t) :
    α.eval p t =
      Ext.pull (fderiv ℝ (e ∘ p) t) (α.eval e.symm (e (p t))) := by
  have h : p =ᶠ[𝓝 t] e.symm ∘ e ∘ p :=
    (hp.continuousAt.tendsto.eventually (e.eventually_left_inv hx)).mono fun _ hy => hy.symm
  exact (α.eval_congr h).trans
    (α.eval_comp' (f := e ∘ p) (e.symm.smoothAt (e.map_source hx)) ((e.smoothAt hx).comp hp))

theorem eval_chart_change {l : Reg} (e' : RegChart l X F)
    (h : x ∈ e.source) (h' : x ∈ e'.source) :
    α.eval e.symm (e x) =
      Ext.pull (fderiv ℝ (e' ∘ e.symm) (e x)) (α.eval e'.symm (e' x)) := by
  rw [α.eval_of_chart e' (by rwa [e.left_inv h]) (e.symm.smoothAt (e.map_source h)), e.left_inv h]

variable {α}

theorem eqAt_chart (hx : x ∈ e.source) {β : Form X U'} :
    α.EqAt β x ↔ α.eval e.symm (e x) = β.eval e.symm (e x) := by
  constructor
  · intro h
    exact (show α.EqAt β (e.symm (e x)) from (e.left_inv hx).symm ▸ h).eval
  · rintro h _ _ _ rfl hp
    rw [α.eval_of_chart e hx hp, β.eval_of_chart e hx hp, h]

theorem zeroAt_chart (hx : x ∈ e.source) :
    α.ZeroAt x ↔ α.eval e.symm (e x) = 0 :=
  (eqAt_chart e hx).trans (by simp)

/-- Form on a single chart. -/
@[expose] def ofSingle (hU : (U : Set X) ⊆ e.source)
    (a : E → Ext E) (ha : SmoothOn a (e.imageOpen U)) : Form X U :=
  pull e (fun _ hx => e.smoothAt (hU hx)) (fun _ hx => e.mapsTo_imageOpen (hU hx) hx)
    (ofModel a ha)

theorem eval_ofSingle {hU : (U : Set X) ⊆ e.source} {a : E → Ext E}
    {ha : SmoothOn a (e.imageOpen U)} {y} (hy : y ∈ e.imageOpen U) :
    (ofSingle e hU a ha).eval e.symm y = a y := by
  erw [ofSingle, eval_pull (e.tests_imageOpen hy),
    eval_congr _ (show e ∘ e.symm =ᶠ[𝓝 y] id from e.eventually_right_inv hy.1),
    eval_id_ofModel hy]

end

/-- Construct a form by data on a cover by charts. -/
theorem chart_gluing {ι : Type*} {M : ι → Type*}
    [∀ i, NormedAddCommGroup (M i)] [∀ i, NormedSpace ℝ (M i)]
    [∀ i, FiniteDimensional ℝ (M i)] [∀ i, Plots (M i)] [∀ i, IsSmoothModel (M i)]
    (e : ∀ i, RegChart k X (M i)) (cover : ∀ x ∈ U, ∃ i, x ∈ (e i).source)
    (a : ∀ i, M i → Ext (M i)) (ha : ∀ i, SmoothOn (a i) ((e i).imageOpen U))
    (agree : ∀ i j x, x ∈ (e i).source → x ∈ (e j).source → x ∈ U →
      a i (e i x) = Ext.pull (fderiv ℝ (e j ∘ (e i).symm) (e i x)) (a j (e j x))) :
    ∃ α : Form X U, ∀ i y, y ∈ (e i).imageOpen U → α.eval (e i).symm y = a i y := by
  let V i := (e i).openSource ⊓ U
  let b (i) : Form X (V i) := ofSingle (e i) (fun _ h => h.1) (a i)
    ((ha i).mono (fun _ h => ⟨h.1,h.2.2⟩))
  have eval_b i y (hy : y ∈ (e i).imageOpen U) : (b i).eval (e i).symm y = a i y :=
    eval_ofSingle (e i) ⟨hy.1,(e i).map_target hy.1,hy.2⟩
  have cover' : ∀ x ∈ U, ∃ i, x ∈ V i :=
    fun x hx => (cover x hx).imp fun _ hi => ⟨hi,hx⟩
  have agree' : ∀ i j x, x ∈ U → x ∈ V i → x ∈ V j → (b i).EqAt (b j) x := by
    intro i j x hx hi hj
    rw [eqAt_chart (e i) hi.1, (b j).eval_chart_change (e i) (e j) hi.1 hj.1,
      eval_b i _ ((e i).mapsTo_imageOpen hi.1 hx), eval_b j _ ((e j).mapsTo_imageOpen hj.1 hx)]
    exact agree i j x hi.1 hj.1 hx
  obtain ⟨α,hα⟩ := gluing b cover' agree'
  exact ⟨α, fun i y hy =>
    (hα i _ hy.2 ⟨(e i).map_target hy.1,hy.2⟩).eval.trans (eval_b i y hy)⟩

/-- Conditions to prescribe a form by chart data. -/
structure ChartData (U : Opens X) (a : ∀ n, Chart X (Cn n) → Cn n → Ext (Cn n)) : Prop where
  smooth {n : ℕ} (e) : SmoothOn (a n e) (e.imageOpen U)
  agree {n m : ℕ} (e : Chart X (Cn n)) (e' : Chart X (Cn m)) {x : X}
      (h : x ∈ e.source) (h' : x ∈ e'.source) (hx : x ∈ U) :
    a n e (e x) = Ext.pull (fderiv ℝ (e' ∘ e.symm) (e x)) (a m e' (e' x))

theorem chartData (α : Form X U) : ChartData U (fun _ e => α.eval e.symm) where
  smooth := α.smoothOn_chart
  agree e e' _ h h' _ := α.eval_chart_change e e' h h'

section
variable [CManifold X]

theorem ext_chart {α β : Form X U}
    (h : ∀ n (e : Chart X (Cn n)) y, y ∈ e.imageOpen U → α.eval e.symm y = β.eval e.symm y) :
    α = β := by
  refine ext_of_eqAt fun x hx => ?_
  obtain ⟨n,e,he⟩ := CManifold.exists_dim x
  exact (eqAt_chart e he).mpr (h n e _ (e.mapsTo_imageOpen he hx))

theorem hasDeg_of_chart {α : Form X U} {k : ℤ}
    (h : ∀ n (e : Chart X (Cn n)) y, y ∈ e.imageOpen U → (α.eval e.symm y).HasDeg k) :
    α.HasDeg k := by
  unfold HasDeg
  refine ext_chart fun n e y hy => ?_
  rw [eval_scale, eval_smul]; exact h n e y hy

section
variable (a : ∀ n, Chart X (Cn n) → Cn n → Ext (Cn n))

theorem chartData_iff :
    ChartData U a ↔ ∃ α : Form X U,
      ∀ n e y, y ∈ e.imageOpen U → α.eval e.symm y = a n e y := by
  constructor
  · intro h
    let ι := Σ n, Chart X (Cn n)
    have cov : ∀ x ∈ U, ∃ i : ι, x ∈ i.2.source := by
      intro x _
      obtain ⟨n,e,he⟩ := CManifold.exists_dim x
      exact ⟨⟨n,e⟩,he⟩
    obtain ⟨α,hα⟩ := chart_gluing (M := fun i : ι => Cn i.1) (fun i => i.2) cov
      (fun i => a _ i.2) (fun i => h.smooth i.2) (fun i j _ => h.agree i.2 j.2)
    exact ⟨α, fun n e => hα ⟨n,e⟩⟩
  · rintro ⟨α,h⟩
    constructor
    · exact fun e => (α.smoothOn_chart e).congr (e.imageOpen U).isOpen
        (fun _ hy => h _ e _ hy)
    · intro _ _ e e' x he he' hx
      rw [← h _ e _ (e.mapsTo_imageOpen he hx), ← h _ e' _ (e'.mapsTo_imageOpen he' hx)]
      exact α.eval_chart_change e e' he he'

/-- Constructor by chart data. -/
def ofChart (ha : ChartData U a) : Form X U :=
  ((chartData_iff a).mp ha).choose

variable {a}

theorem eval_ofChart {ha : ChartData U a} {n : ℕ} (e : Chart X (Cn n)) {y}
    (hy : y ∈ e.imageOpen U) : (ofChart a ha).eval e.symm y = a n e y :=
  ((chartData_iff a).mp ha).choose_spec _ e y hy

theorem ofChart_eval (α : Form X U) : ofChart _ α.chartData = α :=
  ext_chart (fun _ _ _ h => eval_ofChart _ h)

end

end

theorem HasDeg.zeroAt_of_dim {α : Form X U} {k : ℤ} (h : α.HasDeg k)
    {n : ℕ} (hd : HasDim x n) (hlt : 2 * (n : ℤ) < k) :
    α.ZeroAt x := by
  obtain ⟨e,he⟩ := hd
  rw [zeroAt_chart e he]
  exact (h.eval e.symm (e x)).eq_zero_of_lt (by
    simpa [Cn, Module.finrank_pi_fintype, mul_comm] using hlt)

theorem HasDeg.eq_zero_of_dim {α : Form X U} {k : ℤ} (h : α.HasDeg k)
    (hlt : ∀ x ∈ U, ∃ n, HasDim x n ∧ 2 * (n : ℤ) < k) :
    α = 0 := by
  refine ext_of_eqAt fun x hx => ?_
  obtain ⟨n,hd,hn⟩ := hlt x hx
  exact h.zeroAt_of_dim hd hn

theorem sum_proj (α : Form X U) (s : Finset ℤ)
    (hs : ∀ x ∈ U, ∃ n, HasDim x n ∧ Finset.Icc 0 (2 * (n : ℤ)) ⊆ s) :
    ∑ k ∈ s, proj k α = α := by
  refine ext_of_eqAt fun x hx => ?_
  obtain ⟨n,⟨e,he⟩,hn⟩ := hs x hx
  rw [eqAt_chart e he, eval_sum]
  simp_rw [eval_proj]
  exact Ext.sum_proj_of_subset (by simpa [Cn, Module.finrank_pi_fintype, mul_comm] using hn) _

/-! ## Pullback across equivalences -/

section
variable {f : X → Y} {g : Y → X}
  (hf : SmoothOn f U) (mf : MapsTo f U V) (hg : SmoothOn g V) (mg : MapsTo g V U)

theorem pull_pull_of_leftInv (h : LeftInvOn g f U) (α : Form X U) :
    pull f hf mf (pull g hg mg α) = α := by
  rw [← pull_comp]
  exact (pull_congr (hf' := regOn_id) (mf' := mapsTo_id _) h α).trans (pull_id α)

include hg mg in
theorem pull_bijective (h : LeftInvOn g f U) (h' : LeftInvOn f g V) :
    Function.Bijective (pull f hf mf) :=
  Function.bijective_iff_has_inverse.mpr ⟨pull g hg mg,
    pull_pull_of_leftInv hg mg hf mf h',
    pull_pull_of_leftInv hf mf hg mg h⟩

end

theorem pull_chart_bijective (e : RegChart k X Y)
    (hU : (U : Set X) ⊆ e.source) (hV : (V : Set Y) ⊆ e.target)
    (mf : MapsTo e U V) (mg : MapsTo e.symm V U) :
    Function.Bijective (pull e (fun _ hx => e.smoothAt (hU hx)) mf) :=
  pull_bijective _ _ (fun _ hy => e.symm.smoothAt (hV hy)) mg
    (fun _ hx => e.left_inv (hU hx)) (fun _ hy => e.right_inv (hV hy))

abbrev toSubtype (U : Opens X) : Form X U →ₐ[ℂ] Form U :=
  pull Subtype.val (fun _ _ => regAt_subtype_val) (fun x _ => x.2)

theorem eval_toSubtype (α : Form X U) {p : E → U} {t} (hp : SmoothAt p t) :
    (toSubtype U α).eval p t = α.eval (Subtype.val ∘ p) t :=
  eval_pull (Tests.top hp)

set_option backward.isDefEq.respectTransparency false in
theorem toSubtype_bijective (U : Opens X) : Function.Bijective (toSubtype U) := by
  cases isEmpty_or_nonempty U with
  | inl => exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  | inr h =>
    let e := Chart.subtype (U : Set X) ⟨_,h.some.2⟩
    have hU : ((⊤ : Opens U) : Set U) ⊆ e.source := by
      intro x _
      simp [e, U.isOpen.interior_eq]
    have hV : (U : Set X) ⊆ e.target := by simp [e, U.isOpen.interior_eq]
    exact pull_chart_bijective e hU hV (fun x _ => x.2) (fun _ _ => trivial)

end Form
end OAI.NumberTheory.Transcendence.Analytic
