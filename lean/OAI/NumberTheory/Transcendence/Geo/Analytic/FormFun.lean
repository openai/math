module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormChart

/-! # Smooth forms: functions

Functions going into sections: `Form.ofFun`. Map out to functions:
`Form.value`, the degree zero coefficient. Degree zero forms amount to
functions smooth on each plot (exactly smooth functions on manifolds).

Also logarithmic differential.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open scoped ComplexConjugate
open OAI.NumberTheory.Transcendence.Analytic

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
  {U U' : Opens X} {V : Opens Y} {x : X}
  {p : E → X} {t : E}

/-- Value (degree zero coefficient) extended by zero. -/
def value (α : Form X U) (x : X) : ℂ :=
  Ext.aug (α.eval (fun _ => x) (0 : ℝ))

variable (α : Form X U)

theorem aug_eval (hp : SmoothAt p t) : Ext.aug (α.eval p t) = α.value (p t) := by
  have h := α.eval_comp' (t := (0 : ℝ)) (q := p) (f := fun _ => t) hp regAt_const
  exact (congrArg Ext.aug h |>.trans (Ext.aug_pull ..)).symm

theorem value_of_notMem (hx : x ∉ U) : α.value x = 0 := by
  rw [value, eval_invalid _ (fun h => hx h.mem), map_zero]

theorem eval_const (x : X) (t : E) :
    α.eval (fun _ => x) t = algebraMap ℂ _ (α.value x) := by
  have h := α.eval_comp' (t := t) (q := fun _ => x) (f := fun _ => (0 : ℝ)) regAt_const regAt_const
  rw [fderiv_fun_const, Pi.zero_apply, Ext.pull_zero] at h
  exact h

theorem EqAt.value {α : Form X U} {β : Form X U'} (h : α.EqAt β x) :
    α.value x = β.value x :=
  congrArg Ext.aug (h.eval (p := fun _ => x) (t := (0 : ℝ)))

def valueLinear (U : Opens X) (x : X) : Form X U →ₗ[ℂ] ℂ :=
  Ext.aug.toLinearMap.comp (evalLinear U (fun _ => x) (0 : ℝ))

@[simp] theorem valueLinear_apply : valueLinear U x α = α.value x := by
  simp [valueLinear,value]

def valueHom (hx : x ∈ U) : Form X U →ₐ[ℂ] ℂ :=
  Ext.aug.comp (evalHom (Tests.const (t := (0 : ℝ)) hx))

@[simp] theorem valueHom_apply (hx : x ∈ U) : valueHom hx α = α.value x := by
  simp [valueHom, value]

@[simp] theorem value_zero (x : X) : (0 : Form X U).value x = 0 := by simp [value]

@[simp] theorem value_one (hx : x ∈ U) : (1 : Form X U).value x = 1 := by
  rw [← valueHom_apply _ hx, map_one]

@[simp] theorem value_algebraMap (c : ℂ) (hx : x ∈ U) :
    (algebraMap ℂ (Form X U) c).value x = c := by
  rw [← valueHom_apply _ hx]; simp

@[simp] theorem value_mul (β : Form X U) (x : X) :
    (α * β).value x = α.value x * β.value x := by simp [value]

@[simp] theorem value_add (β : Form X U) (x : X) :
    (α + β).value x = α.value x + β.value x := by simp [value]

@[simp] theorem value_neg (x : X) : (-α).value x = -α.value x := by simp [value]

@[simp] theorem value_sub (β : Form X U) (x : X) :
    (α - β).value x = α.value x - β.value x := by simp [value]

@[simp] theorem value_smul (c : ℂ) (x : X) : (c • α).value x = c * α.value x := by simp [value]

@[simp] theorem value_sum {ι : Type*} (s : Finset ι) (a : ι → Form X U) (x : X) :
    (∑ i ∈ s, a i).value x = ∑ i ∈ s, (a i).value x := by simp [value]

@[simp] theorem value_sign (x : X) : (sign α).value x = α.value x := by simp [value]

@[simp] theorem value_scale (c : ℂ) (x : X) : (scale c α).value x = α.value x := by simp [value]

theorem value_proj (n : ℤ) (x : X) :
    (proj n α).value x = if n = 0 then α.value x else 0 := by simp [value, Ext.aug_proj]

@[simp] theorem value_bar (x : X) : (bar α).value x = conj (α.value x) := by simp [value]

@[simp] theorem value_d (x : X) : (d α).value x = 0 := by
  by_cases h : x ∈ U
  · rw [value, eval_d _ (Tests.const h), Ext.aug_d]
  · exact value_of_notMem _ h

variable {α} {g : X → Y} {hg : SmoothOn g U} {mg : MapsTo g U V}

theorem value_pull (β : Form Y V) (hx : x ∈ U) :
    (pull g hg mg β).value x = β.value (g x) := by
  rw [value, eval_pull (Tests.const hx)]; rfl

theorem value_restr (le : U ≤ U') (β : Form X U') (hx : x ∈ U) :
    (restr le β).value x = β.value x := (restr_eqAt le β hx).value

theorem pull_const (U : Opens X) (β : Form Y V) {y : Y} (hy : y ∈ V) :
    pull (fun _ => y) regOn_const (fun _ _ => hy) β = algebraMap ℂ (Form X U) (β.value y) := by
  ext _ _ s hp
  erw [eval_pull hp, eval_algebraMap _ hp]
  exact eval_const β y s

theorem HasDeg.value_eq_zero {n : ℤ} (h : α.HasDeg n) (hn : n ≠ 0) (x : X) :
    α.value x = 0 :=
  (h.eval _ _).aug_eq_zero hn

theorem HasDeg.eval_deg_zero (h : α.HasDeg 0) (hp : SmoothAt p t) :
    α.eval p t = algebraMap ℂ _ (α.value (p t)) := by
  rw [← aug_eval _ hp]
  exact (h.eval p t).algebraMap_aug.symm

theorem HasDeg.eqAt_iff {β : Form X U'} (h : α.HasDeg 0) (h' : β.HasDeg 0) :
    α.EqAt β x ↔ α.value x = β.value x := by
  refine ⟨EqAt.value, ?_⟩
  rintro e _ _ _ rfl hp
  rw [h.eval_deg_zero hp, h'.eval_deg_zero hp, e]

theorem HasDeg.ext {β : Form X U} (h : α.HasDeg 0) (h' : β.HasDeg 0)
    (e : ∀ x ∈ U, α.value x = β.value x) : α = β :=
  ext_of_eqAt fun x hx => (h.eqAt_iff h').mpr (e x hx)

theorem contDiffAt_value (α : Form X U) (hp : Tests U p t) :
    ContDiffAt ℝ ∞ (α.value ∘ p) t :=
  ((α.contDiffAt_eval hp).post_linear Ext.aug).congr_of_eventuallyEq
    (hp.eventually.mono fun _ h => (α.aug_eval h.smoothAt).symm)

/-- Smooth on all plots (without separately requiring continuity). -/
@[expose] def TestSmooth (U : Opens X) (f : X → ℂ) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃q : Cn n → X⦄ ⦃s⦄, Tests U q s → ContDiffAt ℝ ∞ (f ∘ q) s

theorem testSmooth_value (α : Form X U) : TestSmooth U α.value :=
  fun _ _ _ => α.contDiffAt_value

variable {f f' : X → ℂ}

theorem testSmooth (hf : SmoothOn f U) : TestSmooth U f :=
  fun _ _ _ hp => ((hf hp.mem).comp hp.smoothAt).contDiffAt

theorem TestSmooth.comp (hf : TestSmooth U f) (hp : Tests U p t) :
    ContDiffAt ℝ ∞ (f ∘ p) t := by
  obtain ⟨_,q,g,hq,hg,rfl⟩ := hp.factor
  exact (hf hq).comp t hg.contDiffAt

theorem TestSmooth.smoothAt_of_chart (hf : TestSmooth U f)
    {k} (e : RegChart k X E) (he : x ∈ e.source) (hx : x ∈ U) :
    SmoothAt f x := by
  have he' := e.tests_symm he hx
  have h : SmoothAt f (e.symm (e x)) := by
    rw [← e.symm.regAt_comp_iff (Reg.smooth_le k) (e.map_source he), smoothAt_iff]
    exact he'.eventually.mono fun _ h => hf.comp h
  rwa [e.left_inv he] at h

theorem TestSmooth.smoothOn [CManifold X] (hf : TestSmooth U f) : SmoothOn f U := by
  intro x hx
  obtain ⟨_,e,he⟩ := CManifold.exists_dim x
  exact hf.smoothAt_of_chart e he hx

theorem smoothOn_value [CManifold X] (α : Form X U) : SmoothOn α.value U :=
  α.testSmooth_value.smoothOn

/-- Degree-zero form from a function smooth in plots. -/
def ofTest (f : X → ℂ) (hf : TestSmooth U f) : Form X U :=
  ofEval (fun _ q s => algebraMap ℂ _ (f (q s)))
    { smooth := fun hp => (hf hp).post_linear (Algebra.linearMap _ _)
      congr := fun _ he => by rw [he.self_of_nhds]
      comp := fun _ _ => by simp }

theorem eval_ofTest {hf : TestSmooth U f} (hp : Tests U p t) :
    (ofTest f hf).eval p t = algebraMap ℂ _ (f (p t)) := by
  obtain ⟨_,q,g,hq,hg,rfl⟩ := hp.factor
  rw [eval_comp _ hq hg, ofTest, eval_ofEval _ _ hq]
  simp

@[simp] theorem value_ofTest {hf : TestSmooth U f} (hx : x ∈ U) :
    (ofTest f hf).value x = f x := by
  rw [value, eval_ofTest (Tests.const hx)]; simp

theorem hasDeg_ofTest (hf : TestSmooth U f) : (ofTest f hf).HasDeg 0 :=
  hasDeg_of_eval fun _ _ _ hp => by rw [eval_ofTest hp]; exact Ext.hasDeg_algebraMap _

theorem HasDeg.ofTest_value (h : α.HasDeg 0) : ofTest α.value α.testSmooth_value = α :=
  (hasDeg_ofTest _).ext h (fun _ hx => value_ofTest hx)

/-- Function as a degree-zero form. -/
@[expose] def ofFun (f : X → ℂ) (hf : SmoothOn f U) : Form X U := ofTest f (testSmooth hf)

theorem eval_ofFun {hf : SmoothOn f U} (hp : Tests U p t) :
    (ofFun f hf).eval p t = algebraMap ℂ _ (f (p t)) :=
  eval_ofTest hp

@[simp] theorem value_ofFun {hf : SmoothOn f U} (hx : x ∈ U) : (ofFun f hf).value x = f x :=
  value_ofTest hx

theorem hasDeg_ofFun (hf : SmoothOn f U) : (ofFun f hf).HasDeg 0 := hasDeg_ofTest _

theorem HasDeg.ofFun_value [CManifold X] (h : α.HasDeg 0) :
    ofFun α.value α.smoothOn_value = α :=
  h.ofTest_value

theorem ofFun_inj {hf : SmoothOn f U} {hf' : SmoothOn f' U} :
    ofFun f hf = ofFun f' hf' ↔ EqOn f f' U := by
  constructor
  · intro h x hx
    simpa only [value_ofFun hx] using congrArg (fun α => value α x) h
  · intro h
    ext _ _ _ hp
    rw [eval_ofFun hp, eval_ofFun hp, h hp.mem]

theorem ofFun_eq_iff {hf : SmoothOn f U} :
    ofFun f hf = α ↔ α.HasDeg 0 ∧ EqOn f α.value U := by
  constructor
  · rintro rfl
    exact ⟨hasDeg_ofFun _, fun _ hx => (value_ofFun hx).symm⟩
  · rintro ⟨ha,h⟩
    exact (hasDeg_ofFun _).ext ha (fun _ hx => (value_ofFun hx).trans (h hx))

theorem pull_ofFun {a : Y → ℂ} (ha : SmoothOn a V) :
    pull g hg mg (ofFun a ha) = ofFun (a ∘ g) (ha.comp hg mg) := by
  ext _ _ _ hp
  rw [eval_pull hp, eval_ofFun (hp.map hg mg), eval_ofFun hp]
  rfl

theorem restr_ofFun (le : U ≤ U') (hf : SmoothOn f U') :
    restr le (ofFun f hf) = ofFun f (hf.mono le) :=
  pull_ofFun hf

@[simp] theorem ofFun_const (c : ℂ) :
    ofFun (fun _ => c) regOn_const = algebraMap ℂ (Form X U) c := by
  ext _ _ _ hp
  rw [eval_ofFun hp, eval_algebraMap _ hp]

theorem bar_ofFun (hf : SmoothOn f U) :
    bar (ofFun f hf) = ofFun (fun x => conj (f x)) (fun _ hx => (hf hx).conj) := by
  ext _ _ _ hp
  erw [eval_ofFun hp, eval_bar, eval_ofFun hp, Ext.bar_algebraMap]

set_option backward.isDefEq.respectTransparency false in
theorem ofFun_add (hf : SmoothOn f U) (hf' : SmoothOn f' U) :
    ofFun (fun x => f x + f' x) (fun _ hx => (hf hx).add (hf' hx)) =
      ofFun f hf + ofFun f' hf' := by
  ext _ _ _ hp; simp [eval_ofFun hp]

set_option backward.isDefEq.respectTransparency false in
theorem ofFun_sub (hf : SmoothOn f U) (hf' : SmoothOn f' U) :
    ofFun (fun x => f x - f' x) (fun _ hx => (hf hx).sub (hf' hx)) =
      ofFun f hf - ofFun f' hf' := by
  ext _ _ _ hp; simp [eval_ofFun hp]

set_option backward.isDefEq.respectTransparency false in
theorem ofFun_mul (hf : SmoothOn f U) (hf' : SmoothOn f' U) :
    ofFun (fun x => f x * f' x) (fun _ hx => (hf hx).mul (hf' hx)) =
      ofFun f hf * ofFun f' hf' := by
  ext _ _ _ hp; simp [eval_ofFun hp]

set_option backward.isDefEq.respectTransparency false in
theorem ofFun_neg (hf : SmoothOn f U) :
    ofFun (fun x => -f x) (fun _ hx => (hf hx).neg) = -ofFun f hf := by
  ext _ _ _ hp; simp [eval_ofFun hp]

theorem ofFun_smul (c : ℂ) (hf : SmoothOn f U) :
    ofFun (fun x => c * f x) (fun _ hx => regAt_const.mul (hf hx)) = c • ofFun f hf := by
  rw [ofFun_mul regOn_const hf, ofFun_const, Algebra.smul_def]

set_option backward.isDefEq.respectTransparency false in
theorem ofFun_sum {ι : Type*} (s : Finset ι) (a : ι → X → ℂ)
    (ha : ∀ i, SmoothOn (a i) U) :
    ofFun (fun x => ∑ i ∈ s, a i x) (fun _ hx => RegAt.sum (fun i _ => ha i hx)) =
      ∑ i ∈ s, ofFun (a i) (ha i) := by
  ext _ _ _ hp; simp [eval_ofFun hp]

theorem eval_d_ofTest {hf : TestSmooth U f} (hp : Tests U p t) :
    (d (ofTest f hf)).eval p t = Ext.ι (fderiv ℝ (f ∘ p) t) := by
  rw [eval_d _ hp,
    ← Ext.d_algebraMap ((hf.comp hp).differentiableAt (by simp))]
  exact Ext.d_congr (hp.eventually.mono fun _ h => eval_ofTest h)

theorem eval_d_ofFun {hf : SmoothOn f U} (hp : Tests U p t) :
    (d (ofFun f hf)).eval p t = Ext.ι (fderiv ℝ (f ∘ p) t) :=
  eval_d_ofTest hp

theorem HasDeg.eval_d_deg_zero (h : α.HasDeg 0) (hp : Tests U p t) :
    (Form.d α).eval p t = Ext.ι (fderiv ℝ (α.value ∘ p) t) := by
  conv_lhs => rw [← h.ofTest_value]
  exact eval_d_ofTest hp

theorem d_ofFun_cov (D : Opens E) (ℓ : Cov E) :
    d (ofFun ℓ (fun _ _ => smoothAt_clm ℓ)) = constModel D (Ext.ι ℓ) := by
  refine ext_model fun t ht => ?_
  erw [eval_d_ofFun (Tests.id ht), Function.comp_id, ℓ.fderiv, eval_id_constModel _ ht]

theorem HasDeg.mul_self_odd {n : ℤ} (h : α.HasDeg n) (hn : Odd n) : α * α = 0 := by
  have e := h.comm h
  rw [(hn.mul hn).neg_one_zpow, neg_one_smul] at e
  have z : (2 : ℂ) • (α * α) = 0 := by
    rw [two_smul ℂ]
    exact eq_neg_iff_add_eq_zero.mp e
  exact (smul_eq_zero.mp z).resolve_left (by norm_num)

@[simp] theorem sign_ofFun (hf : SmoothOn f U) : sign (ofFun f hf) = ofFun f hf := by
  simp [(hasDeg_ofFun hf).sign_eq]

theorem ofFun_comm (hf : SmoothOn f U) (α : Form X U) :
    ofFun f hf * α = α * ofFun f hf :=
  (hasDeg_ofFun _).comm_zero _

/-! ## Logarithmic differential -/

variable (hf : SmoothOn f U) (hf' : SmoothOn f' U)
  (hn : ∀ x ∈ U, f x ≠ 0) (hn' : ∀ x ∈ U, f' x ≠ 0)

theorem ofFun_mul_inv :
    ofFun f hf * ofFun (fun x => (f x)⁻¹) (fun x h => (hf h).inv (hn x h)) = 1 := by
  ext _ _ _ hp
  erw [eval_mul, eval_ofFun hp, eval_ofFun hp, eval_one hp,
    ← map_mul, mul_inv_cancel₀ (hn _ hp.mem), map_one]

include hn in
theorem isUnit_ofFun : IsUnit (ofFun f hf) :=
  ⟨⟨_,_,ofFun_mul_inv hf hn, (ofFun_comm hf _).symm.trans (ofFun_mul_inv hf hn)⟩,rfl⟩

/-- Logarithmic differential, with no normalization factor. -/
@[expose] def dlog (f : X → ℂ) (hf : SmoothOn f U) (hn : ∀ x ∈ U, f x ≠ 0) : Form X U :=
  ofFun (fun x => (f x)⁻¹) (fun x h => (hf h).inv (hn x h)) * d (ofFun f hf)

theorem eval_dlog (hp : Tests U p t) :
    (dlog f hf hn).eval p t = (f (p t))⁻¹ • Ext.ι (fderiv ℝ (f ∘ p) t) := by
  erw [dlog, eval_mul, eval_ofFun hp, eval_d_ofFun hp, Algebra.smul_def]

theorem hasDeg_dlog : (dlog f hf hn).HasDeg 1 :=
  (hasDeg_ofFun _).mul (hasDeg_ofFun hf).d

theorem mul_dlog : ofFun f hf * dlog f hf hn = d (ofFun f hf) := by
  rw [dlog, ← mul_assoc, ofFun_mul_inv hf hn, one_mul]

theorem dlog_eq_iff :
    dlog f hf hn = α ↔ d (ofFun f hf) = ofFun f hf * α := by
  rw [← mul_dlog hf hn, (isUnit_ofFun hf hn).mul_right_inj]

@[simp] theorem d_dlog : d (dlog f hf hn) = 0 := by
  have h := congrArg d (mul_dlog hf hn)
  rw [d_mul, sign_ofFun, d_d, ← mul_dlog hf hn, mul_assoc,
    (hasDeg_dlog hf hn).mul_self_odd odd_one, mul_zero, zero_add] at h
  exact (isUnit_ofFun hf hn).mul_left_cancel (by rw [mul_zero,h])

theorem dlog_mul :
    dlog (fun x => f x * f' x) (fun _ h => (hf h).mul (hf' h))
      (fun x h => mul_ne_zero (hn x h) (hn' x h)) =
    dlog f hf hn + dlog f' hf' hn' := by
  erw [dlog_eq_iff, ofFun_mul hf hf', d_mul, sign_ofFun, mul_add,
    mul_assoc, ofFun_comm hf', ← mul_assoc, mul_dlog]
  rw [mul_assoc, mul_dlog]

theorem pull_dlog {a : Y → ℂ} (ha : SmoothOn a V) (hn : ∀ x ∈ V, a x ≠ 0) :
    pull g hg mg (dlog a ha hn) =
      dlog (a ∘ g) (ha.comp hg mg) (fun _ h => hn _ (mg h)) := by
  erw [dlog, dlog, map_mul, ← d_pull, pull_ofFun, pull_ofFun]
  rfl

theorem bar_dlog :
    bar (dlog f hf hn) = dlog (fun x => conj (f x))
      (fun _ h => (hf h).conj) (fun x h => by simp [hn x h]) := by
  erw [eq_comm, dlog_eq_iff, ← bar_ofFun hf, d_bar, ← map_mul, mul_dlog]

end Form
end OAI.NumberTheory.Transcendence.Analytic
