module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormLocal

/-! # Smooth forms: grading, conjugation, exterior differential

Degree by scaling. `Form.proj` projects to components; `Form.HasDeg`
for homogeneous forms. Conjugation of coefficients is `Form.bar`,
exterior derivative `Form.d`.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

open OAI.NumberTheory.Transcendence.Analytic
open scoped ComplexConjugate

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
  {U U' : Opens X} {V : Opens Y}

section
variable (T : ∀ n, Ext (Cn n) →L[ℝ] Ext (Cn n))
  (hT : ∀ m n (g : Cn m →L[ℝ] Cn n) a, T m (Ext.pull g a) = Ext.pull g (T n a))

/-- Define an operation on forms pointwise. -/
def pointwise (α : Form X U) : Form X U :=
  ofEval (fun n q s => T n (α.eval q s))
    ⟨fun h => (T _).contDiff.contDiffAt.comp _ (α.contDiffAt_eval h),
      fun _ he => congrArg _ (α.eval_congr he),
      fun h hg => by rw [α.eval_comp h hg, hT]⟩

theorem eval_pointwise (α : Form X U) (S : Ext E → Ext E) (h0 : S 0 = 0)
    (hS : ∀ n (g : E →L[ℝ] Cn n) a, S (Ext.pull g a) = Ext.pull g (T n a))
    (p : E → X) (t : E) : (pointwise T hT α).eval p t = S (α.eval p t) := by
  by_cases h : Tests U p t
  · obtain ⟨_,q,f,hq,hf,rfl⟩ := h.factor
    rw [eval_comp _ hq hf, α.eval_comp hq hf, hS, pointwise, eval_ofEval _ _ hq]
  · rw [eval_invalid _ h, eval_invalid _ h, h0]

end

private def scale' (c : ℂ) : Form X U → Form X U :=
  pointwise (fun _ => asCLM (Ext.scale c))
    (fun _ _ g a => by simp [Ext.scale_pull])

private theorem eval_scale' (c : ℂ) (α : Form X U) (p : E → X) (t : E) :
    (scale' c α).eval p t = Ext.scale c (α.eval p t) :=
  eval_pointwise (fun _ => asCLM (Ext.scale c))
    (fun _ _ g a => by simp [Ext.scale_pull]) α _ (map_zero _)
    (fun _ g a => by simp [Ext.scale_pull]) p t

/-- Degree scaling. -/
def scale (c : ℂ) : Form X U →ₐ[ℂ] Form X U where
  toFun := scale' c
  map_add' := by intro _ _; ext; simp [eval_scale']
  map_zero' := by ext; simp [eval_scale']
  map_mul' := by intro _ _; ext; simp [eval_scale']
  map_one' := by ext _ _ _ h; simp [eval_scale', h]
  commutes' := by intro r; ext _ _ _ h; simp [eval_scale', h]

private def proj' (n : ℤ) : Form X U → Form X U :=
  pointwise (fun _ => asCLM (Ext.proj n))
    (fun _ _ g a => by simp [Ext.proj_pull])

private theorem eval_proj' (n : ℤ) (α : Form X U) (p : E → X) (t : E) :
    (proj' n α).eval p t = Ext.proj n (α.eval p t) :=
  eval_pointwise (fun _ => asCLM (Ext.proj n))
    (fun _ _ g a => by simp [Ext.proj_pull]) α _ (map_zero _)
    (fun _ g a => by simp [Ext.proj_pull]) p t

/-- Projection onto degree `n`. -/
def proj (n : ℤ) : Form X U →ₗ[ℂ] Form X U where
  toFun := proj' n
  map_add' := by intro _ _; ext; simp [eval_proj']
  map_smul' := by intro _ _; ext; simp [eval_proj']

private def bar' : Form X U → Form X U :=
  pointwise (fun _ => asCLM Ext.bar)
    (fun _ _ g a => by simp [Ext.bar_pull])

private theorem eval_bar' (α : Form X U) (p : E → X) (t : E) :
    (bar' α).eval p t = Ext.bar (α.eval p t) :=
  eval_pointwise (fun _ => asCLM Ext.bar)
    (fun _ _ g a => by simp [Ext.bar_pull]) α _ (map_zero _)
    (fun _ g a => by simp [Ext.bar_pull]) p t

/-- Coefficient conjugation. -/
def bar : Form X U →ₐ[ℝ] Form X U where
  toFun := bar'
  map_add' := by intro _ _; ext; simp [eval_bar']
  map_zero' := by ext; simp [eval_bar']
  map_mul' := by intro _ _; ext; simp [eval_bar']
  map_one' := by ext _ _ _ h; simp [eval_bar', h]
  commutes' := by intro r; ext _ _ _ h; simp [eval_bar', IsScalarTower.algebraMap_apply ℝ ℂ (Form X U), h]

/-- Sign involution by parity of degree. -/
@[expose] def sign : Form X U →ₐ[ℂ] Form X U := scale (-1)

variable {α β : Form X U} {β' : Form X U'} {x : X}
  {f : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}

@[simp] theorem eval_scale (c : ℂ) (α : Form X U) (p : E → X) (t : E) :
    (scale c α).eval p t = Ext.scale c (α.eval p t) :=
  eval_scale' c α p t

theorem EqAt.scale (h : α.EqAt β' x) (c : ℂ) : (scale c α).EqAt (scale c β') x := by
  intro _ _ _ e hq
  simp [h e hq]

theorem scale_pull (c : ℂ) (b : Form Y V) :
    scale c (pull f hf mf b) = pull f hf mf (scale c b) := by
  ext _ _ _ hp; simp [eval_pull hp]

theorem scale_restr (c : ℂ) (le : U ≤ U') (b : Form X U') :
    scale c (restr le b) = restr le (scale c b) := scale_pull c b

@[simp] theorem eval_proj (n : ℤ) (α : Form X U) (p : E → X) (t : E) :
    (proj n α).eval p t = Ext.proj n (α.eval p t) :=
  eval_proj' n α p t

theorem EqAt.proj (h : α.EqAt β' x) (n : ℤ) : (proj n α).EqAt (proj n β') x := by
  intro _ _ _ e hq
  simp [h e hq]

theorem proj_pull (n : ℤ) (b : Form Y V) :
    proj n (pull f hf mf b) = pull f hf mf (proj n b) := by
  ext _ _ _ hp; simp [eval_pull hp]

theorem proj_restr (n : ℤ) (le : U ≤ U') (b : Form X U') :
    proj n (restr le b) = restr le (proj n b) := proj_pull n b

@[simp] theorem eval_bar (α : Form X U) (p : E → X) (t : E) :
    (bar α).eval p t = Ext.bar (α.eval p t) :=
  eval_bar' α p t

theorem EqAt.bar (h : α.EqAt β' x) : (bar α).EqAt (bar β') x := by
  intro _ _ _ e hq
  simp [h e hq]

theorem bar_pull (b : Form Y V) :
    bar (pull f hf mf b) = pull f hf mf (bar b) := by
  ext _ _ _ hp; simp [eval_pull hp]

theorem bar_restr (le : U ≤ U') (b : Form X U') :
    bar (restr le b) = restr le (bar b) := bar_pull b

@[simp] theorem eval_sign (α : Form X U) (p : E → X) (t : E) :
    (sign α).eval p t = Ext.sign (α.eval p t) :=
  eval_scale (-1) α p t

theorem EqAt.sign (h : α.EqAt β' x) : (sign α).EqAt (sign β') x := by
  intro _ _ _ e hq
  simp [h e hq]

theorem sign_pull (b : Form Y V) :
    sign (pull f hf mf b) = pull f hf mf (sign b) := by
  ext _ _ _ hp; simp [eval_pull hp]

theorem sign_restr (le : U ≤ U') (b : Form X U') :
    sign (restr le b) = restr le (sign b) := sign_pull b

variable {n m : ℤ}

@[simp] theorem scale_one (α : Form X U) : scale 1 α = α := by ext; simp
@[simp] theorem scale_scale (c c' : ℂ) (α : Form X U) :
    scale c (scale c' α) = scale (c * c') α := by ext; simp

@[simp] theorem sign_sign (α : Form X U) : sign (sign α) = α := by ext; simp
@[simp] theorem bar_bar (α : Form X U) : bar (bar α) = α := by ext; simp
@[simp] theorem bar_smul (c : ℂ) (α : Form X U) : bar (c • α) = conj c • bar α := by ext; simp
@[simp] theorem bar_algebraMap (c : ℂ) :
    bar (algebraMap ℂ (Form X U) c) = algebraMap ℂ _ (conj c) := by
  ext _ _ _ h
  simp [h]

theorem bar_scale (c : ℂ) (α : Form X U) : bar (scale c α) = scale (conj c) (bar α) := by
  ext; simp [Ext.bar_scale]

theorem bar_sign (α : Form X U) : bar (sign α) = sign (bar α) := by ext; simp [Ext.bar_sign]

theorem proj_bar (n : ℤ) (α : Form X U) : proj n (bar α) = bar (proj n α) := by
  ext; simp [Ext.proj_bar]

theorem proj_scale (n : ℤ) (c : ℂ) (α : Form X U) :
    proj n (scale c α) = scale c (proj n α) := by ext; simp [Ext.proj_scale]

theorem proj_sign (n : ℤ) (α : Form X U) : proj n (sign α) = sign (proj n α) := proj_scale ..

/-! ## Homogeneous forms -/

/-- Homogeneous of degree `n`, detected by scaling by 2. -/
@[expose] def HasDeg (α : Form X U) (n : ℤ) : Prop :=
  scale 2 α = (2 : ℂ) ^ n • α

theorem hasDeg_algebraMap (c : ℂ) : HasDeg (algebraMap ℂ (Form X U) c) 0 := by simp [HasDeg]

@[simp] theorem hasDeg_zero (n : ℤ) : HasDeg (0 : Form X U) n := by simp [HasDeg]
theorem hasDeg_one : HasDeg (1 : Form X U) 0 := by simp [HasDeg]

theorem HasDeg.add (hα : HasDeg α n) (hβ : HasDeg β n) : HasDeg (α + β) n := by
  unfold HasDeg at *
  rw [map_add, hα, hβ, smul_add]

theorem HasDeg.neg (hα : HasDeg α n) : HasDeg (-α) n := by
  unfold HasDeg at *
  rw [map_neg, hα, smul_neg]

theorem HasDeg.sub (hα : HasDeg α n) (hβ : HasDeg β n) : HasDeg (α - β) n :=
  sub_eq_add_neg α β ▸ hα.add hβ.neg

theorem HasDeg.smul (hα : HasDeg α n) (c : ℂ) : HasDeg (c • α) n := by
  unfold HasDeg at *
  rw [map_smul, hα, smul_comm]

theorem HasDeg.mul (hα : HasDeg α m) (hβ : HasDeg β n) : HasDeg (α * β) (m+n) := by
  unfold HasDeg at *
  rw [map_mul, hα, hβ, smul_mul_smul_comm, zpow_add₀ (by norm_num)]

theorem HasDeg.pow (hα : HasDeg α n) (k : ℕ) : HasDeg (α^k) (k * n) := by
  induction k with
  | zero => simpa using (hasDeg_one (X := X) (U := U))
  | succ k h =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    exact h.mul hα

@[expose] def piece (n : ℤ) : Submodule ℂ (Form X U) where
  carrier := {α | HasDeg α n}
  add_mem' := HasDeg.add
  smul_mem' c _ h := HasDeg.smul h c
  zero_mem' := hasDeg_zero _

@[simp] theorem mem_piece : α ∈ piece n ↔ HasDeg α n := Iff.rfl

theorem hasDeg_sum {I : Type*} {s : Finset I} {f : I → Form X U} (h : ∀ i ∈ s, HasDeg (f i) n) :
    HasDeg (∑ i ∈ s, f i) n := (piece n).sum_mem h

theorem HasDeg.eval (h : α.HasDeg n) (p : E → X) (t : E) :
    (α.eval p t).HasDeg n := by
  unfold HasDeg at h
  rw [Ext.HasDeg, ← eval_scale, h, eval_smul]

theorem hasDeg_of_eval
    (h : ∀ (k : ℕ) (q : Cn k → X) s, Tests U q s → (α.eval q s).HasDeg n) :
    α.HasDeg n := by
  unfold HasDeg
  ext _ _ _ hp
  rw [eval_scale, eval_smul]
  exact h _ _ _ hp

theorem HasDeg.pull {b : Form Y V} (h : b.HasDeg n)
    (hf : SmoothOn f U) (mf : MapsTo f U V) :
    (pull f hf mf b).HasDeg n := by
  unfold HasDeg at *
  rw [scale_pull, h, map_smul]

theorem HasDeg.restr (h : β'.HasDeg n) (le : U ≤ U') : (restr le β').HasDeg n := h.pull _ _

theorem HasDeg.scale (h : α.HasDeg n) (c : ℂ) : (scale c α).HasDeg n := by
  refine hasDeg_of_eval fun _ q s _ => ?_
  rw [eval_scale]; exact (h.eval q s).scale c

theorem HasDeg.sign (h : α.HasDeg n) : (sign α).HasDeg n := h.scale _

theorem HasDeg.bar (h : α.HasDeg n) : (bar α).HasDeg n := by
  refine hasDeg_of_eval fun _ q s _ => ?_
  rw [eval_bar]; exact (h.eval q s).bar

theorem hasDeg_proj (n : ℤ) (α : Form X U) : (proj n α).HasDeg n := by
  refine hasDeg_of_eval fun _ _ _ _ => ?_
  rw [eval_proj]; exact Ext.hasDeg_proj ..

theorem HasDeg.proj_eq (h : α.HasDeg m) (n : ℤ) :
    proj n α = if n = m then α else 0 := by
  ext _ q s _
  rw [eval_proj, (h.eval q s).proj_eq]
  split
  · rfl
  · simp

theorem HasDeg.proj_self (h : α.HasDeg n) : proj n α = α := by rw [h.proj_eq, ite_eq_left rfl]

theorem proj_eq_self_iff : proj n α = α ↔ α.HasDeg n :=
  ⟨fun h => h ▸ hasDeg_proj n α, fun h => h.proj_self⟩

theorem proj_proj (m n : ℤ) (α : Form X U) :
    proj m (proj n α) = if m = n then proj n α else 0 :=
  (hasDeg_proj _ _).proj_eq _

theorem HasDeg.unique (h : α.HasDeg m) (h' : α.HasDeg n) (hne : α ≠ 0) : m = n := by
  by_contra ne
  exact hne (h.proj_self.symm.trans <| (h'.proj_eq m).trans (ite_eq_right ne))

theorem ext_proj (h : ∀ n, proj n α = proj n β) : α = β := by
  ext
  exact Ext.ext_proj fun n => by rw [← eval_proj, h, eval_proj]

theorem HasDeg.eq_zero_of_neg (h : α.HasDeg n) (hn : n < 0) : α = 0 := by
  ext _ q s _
  rw [eval_zero]; exact (h.eval q s).eq_zero_of_neg hn

theorem HasDeg.proj_mul_right (h : α.HasDeg n) (m : ℤ) (β : Form X U) :
    proj m (α * β) = α * proj (m-n) β := by
  ext _ q s _
  simp [(h.eval q s).proj_mul_right]

theorem HasDeg.proj_mul_left (h : β.HasDeg n) (m : ℤ) (α : Form X U) :
    proj m (α * β) = proj (m-n) α * β := by
  ext _ q s _
  simp [(h.eval q s).proj_mul_left]

theorem HasDeg.scale_eq (h : α.HasDeg n) (c : ℂ) : Form.scale c α = c ^ n • α := by
  ext _ q s _
  simp [(h.eval q s).scale_eq]

theorem HasDeg.sign_eq (h : α.HasDeg n) : Form.sign α = (-1 : ℂ) ^ n • α := h.scale_eq _

theorem HasDeg.comm_right (h : α.HasDeg n) (β : Form X U) :
    α * β = Form.scale ((-1 : ℂ) ^ n) β * α := by
  ext _ q s _
  rw [eval_mul, eval_mul, eval_scale]
  exact (h.eval q s).comm_right _

theorem HasDeg.comm (h : α.HasDeg m) (h' : β.HasDeg n) :
    α * β = (-1 : ℂ) ^ (m * n) • (β * α) := by
  rw [h.comm_right, h'.scale_eq, smul_mul_assoc, zpow_mul]

theorem HasDeg.comm_zero (h : α.HasDeg 0) (β : Form X U) : α * β = β * α := by
  rw [h.comm_right, zpow_zero, scale_one]

theorem HasDeg.comm_one (h : α.HasDeg 1) (β : Form X U) : α * β = Form.sign β * α := by
  rw [h.comm_right, zpow_one, Form.sign]

/-! ## Exterior derivative -/

variable {p : E → X} {t : E}

private theorem d_eval_comp
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Plots F] [IsSmoothModel F]
    (α : Form X U) {q : F → X} {g : E → F}
    (hq : Tests U q (g t)) (hg : SmoothAt g t) :
    Ext.d (α.eval (q ∘ g)) t =
      Ext.pull (fderiv ℝ g t) (Ext.d (α.eval q) (g t)) := by
  have e : α.eval (q ∘ g) =ᶠ[𝓝 t] Ext.pullback g (α.eval q) := by
    filter_upwards [hg.eventually, hg.continuousAt.tendsto.eventually hq.eventually]
    exact fun _ hg' hq' => α.eval_comp hq' hg'
  exact (Ext.d_congr e).trans (Ext.d_pullback hg.contDiffAt (α.differentiableAt_eval hq))

private def d' (α : Form X U) : Form X U :=
  ofEval (fun _ q => Ext.d (α.eval q))
    { smooth := fun hp => Ext.contDiffAt_d (α.contDiffAt_eval hp)
      congr := fun _ he => Ext.d_congr (he.eventuallyEq_nhds.mono fun _ hx => α.eval_congr hx)
      comp := α.d_eval_comp }

private theorem eval_d' (hp : Tests U p t) :
    (d' α).eval p t = Ext.d (α.eval p) t := by
  obtain ⟨_,q,g,hq,hg,rfl⟩ := hp.factor
  rw [eval_comp _ hq hg, d', eval_ofEval _ _ hq, α.d_eval_comp hq hg]

/-- Exterior derivative on smooth forms. -/
def d : Form X U →ₗ[ℂ] Form X U where
  toFun := d'
  map_add' α β := by
    ext _ _ _ hp
    rw [eval_add, eval_d' hp, eval_d' hp, eval_d' hp,
      ← Ext.d_add (α.differentiableAt_eval hp) (β.differentiableAt_eval hp)]
    exact Ext.d_congr (.of_forall fun _ => eval_add ..)
  map_smul' c α := by
    ext _ _ _ hp
    rw [eval_smul, eval_d' hp, eval_d' hp,
      ← Ext.d_const_smul _ (α.differentiableAt_eval hp)]
    exact Ext.d_congr (.of_forall fun _ => eval_smul ..)

theorem eval_d (α : Form X U) (hp : Tests U p t) :
    (d α).eval p t = Ext.d (α.eval p) t :=
  eval_d' hp

theorem eventually_eval_d (α : Form X U) (hp : Tests U p t) :
    (d α).eval p =ᶠ[𝓝 t] Ext.d (α.eval p) :=
  hp.eventually.mono fun _ h => α.eval_d h

@[simp] theorem d_d (α : Form X U) : d (d α) = 0 := by
  ext _ _ _ hp
  rw [eval_zero, eval_d _ hp, Ext.d_congr (α.eventually_eval_d hp)]
  exact Ext.d_d (α.contDiffAt_eval hp)

theorem eqAt_d (h : ∀ᶠ x' in 𝓝 x, α.EqAt β' x') (hx : x ∈ U) (hx' : x ∈ U') :
    (d α).EqAt (d β') x := by
  rintro _ _ _ rfl hp
  rw [eval_d _ ⟨hp,hx⟩, eval_d _ ⟨hp,hx'⟩]
  exact Ext.d_congr (eventuallyEq_eval h hp.continuousAt)

@[simp] theorem d_algebraMap (c : ℂ) : d (algebraMap ℂ (Form X U) c) = 0 := by
  ext _ _ _ hp
  rw [eval_zero, eval_d _ hp]
  exact (Ext.d_congr (hp.eventually.mono fun _ h => eval_algebraMap c h)).trans
    (Ext.d_const ..)

@[simp] theorem d_one : d (1 : Form X U) = 0 := by
  simpa using (d_algebraMap (X := X) (U := U) 1)

theorem d_mul (α β : Form X U) :
    d (α * β) = d α * β + sign α * d β := by
  ext _ _ _ hp
  simp only [eval_add, eval_mul, eval_sign, eval_d _ hp,
    ← Ext.d_mul (α.differentiableAt_eval hp) (β.differentiableAt_eval hp)]
  exact Ext.d_congr (.of_forall fun _ => eval_mul ..)

theorem d_bar (α : Form X U) : d (bar α) = bar (d α) := by
  ext _ _ _ hp
  rw [eval_d _ hp, eval_bar, eval_d _ hp, ← Ext.d_bar (α.differentiableAt_eval hp)]
  exact Ext.d_congr (.of_forall fun _ => eval_bar ..)

theorem d_sign (α : Form X U) : d (sign α) = -sign (d α) := by
  ext _ _ _ hp
  rw [eval_d _ hp, eval_neg, eval_sign, eval_d _ hp, ← Ext.d_sign (α.differentiableAt_eval hp)]
  exact Ext.d_congr (.of_forall fun _ => eval_sign ..)

theorem proj_d (n : ℤ) (α : Form X U) : proj n (d α) = d (proj (n-1) α) := by
  ext _ _ _ hp
  rw [eval_proj, eval_d _ hp, eval_d _ hp, Ext.proj_d _ (α.differentiableAt_eval hp)]
  exact Ext.d_congr (.of_forall fun _ => (eval_proj ..).symm)

theorem d_proj (n : ℤ) (α : Form X U) : d (proj n α) = proj (n+1) (d α) := by rw [proj_d]; simp

theorem HasDeg.d (h : α.HasDeg n) : (d α).HasDeg (n+1) := by
  rw [← proj_eq_self_iff, proj_d, add_sub_cancel_right, h.proj_self]

theorem d_pull (b : Form Y V) : d (pull f hf mf b) = pull f hf mf (d b) := by
  ext _ _ _ hp
  rw [eval_d _ hp, eval_pull hp, eval_d _ (hp.map hf mf)]
  exact Ext.d_congr (hp.eventually.mono fun _ h => eval_pull h)

theorem d_restr (le : U ≤ U') (b : Form X U') :
    d (restr le b) = restr le (d b) := d_pull b

/-! ## All components -/

theorem exists_proj_eq (a : ℤ → Form X U) (h : ∀ n, (a n).HasDeg n) :
    ∃ α : Form X U, ∀ n, proj n α = a n := by
  let b (k : ℕ) (q : Cn k → X) (s) :=
    ∑ n ∈ Finset.Icc 0 (Module.finrank ℝ (Cn k) : ℤ), (a n).eval q s
  have e (k : ℕ) q s (n : ℤ) : Ext.proj n (b k q s) = (a n).eval q s := by
    unfold b
    rw [map_sum]
    simp only [((h _).eval q s).proj_eq]
    rw [Finset.sum_ite_eq]
    split
    · rfl
    · rename_i hn
      symm
      by_contra ne
      exact hn (Finset.mem_Icc.mpr (((h n).eval q s).bounds ne))
  have hb : EvalData U b := by
    constructor
    · exact fun hp => _root_.ContDiffAt.sum (fun n _ => (a n).contDiffAt_eval hp)
    · exact fun _ he => Finset.sum_congr rfl fun n _ => (a n).eval_congr he
    · intro _ _ _ _ _ hp hg
      exact Ext.ext_proj fun n => by rw [Ext.proj_pull, e, e, eval_comp _ hp hg]
  refine ⟨ofEval b hb, fun n => ?_⟩
  ext _ _ _ hp
  rw [eval_proj, eval_ofEval _ _ hp, e]

end Form
end OAI.NumberTheory.Transcendence.Analytic
