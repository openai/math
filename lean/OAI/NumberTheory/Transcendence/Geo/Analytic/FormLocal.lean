module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Form

/-! # Smooth forms: pullback, locality and gluing

`EqAt` means equality of the **value** of two forms at a point
(as seen on every plot through the point), and supports comparing
forms on different open sets. Equality of germs can be expressed as
eventual equality of values.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {Z : Type*} [TopologicalSpace Z] [Plots Z]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
  {U U' U'' : Opens X} {V V' : Opens Y} {W : Opens Z}
  {x : X} {p : E → X} {t : E}

/-- Equality of values at a point, extending by zero off domain. -/
@[expose] def EqAt (α : Form X U) (β : Form X U') (x : X) : Prop :=
  ∀ ⦃n : ℕ⦄ ⦃q : Cn n → X⦄ ⦃s⦄, q s = x → SmoothAt q s →
    α.eval q s = β.eval q s

variable {α : Form X U} {β : Form X U'}

@[simp] theorem EqAt.refl (α : Form X U) (x : X) : α.EqAt α x :=
  fun _ _ _ _ _ => rfl

theorem EqAt.symm (h : α.EqAt β x) : β.EqAt α x :=
  fun _ _ _ e hq => (h e hq).symm

theorem EqAt.trans {γ : Form X U''} (h₁ : α.EqAt β x) (h₂ : β.EqAt γ x) : α.EqAt γ x :=
  fun _ _ _ e hq => (h₁ e hq).trans (h₂ e hq)

theorem ext_of_eqAt {α β : Form X U} (h : ∀ x ∈ U, α.EqAt β x) : α = β :=
  Form.ext fun _ _ _ hp => h _ hp.mem rfl hp.smoothAt

theorem eval_comp' {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Plots F] [IsSmoothModel F]
    (α : Form X U) {q : F → X} {f : E → F}
    (hq : SmoothAt q (f t)) (hf : SmoothAt f t) :
    α.eval (q ∘ f) t = Ext.pull (fderiv ℝ f t) (α.eval q (f t)) := by
  by_cases hx : q (f t) ∈ U
  · exact α.eval_comp ⟨hq,hx⟩ hf
  · rw [α.eval_invalid (fun h => hx h.mem), α.eval_invalid (fun h : Tests U (q ∘ f) t => hx h.mem), map_zero]

theorem EqAt.eval (h : α.EqAt β (p t)) : α.eval p t = β.eval p t := by
  by_cases hp : SmoothAt p t
  · obtain ⟨n,q,f,hq,hf,rfl⟩ := (Tests.top hp).factor
    rw [α.eval_comp' hq.smoothAt hf, β.eval_comp' hq.smoothAt hf, h rfl hq.smoothAt]
  · rw [α.eval_invalid (fun h => hp h.smoothAt), β.eval_invalid (fun h => hp h.smoothAt)]

theorem eventuallyEq_eval (h : ∀ᶠ x in 𝓝 (p t), α.EqAt β x)
    (hp : ContinuousAt p t) : α.eval p =ᶠ[𝓝 t] β.eval p :=
  (hp.tendsto.eventually h).mono fun _ hx => hx.eval

theorem eqAt_zero : EqAt (0 : Form X U) (0 : Form X U') x := by
  intro _ _ _ _ _; simp

theorem eqAt_one (h : x ∈ U) (h' : x ∈ U') :
    EqAt (1 : Form X U) (1 : Form X U') x := by
  rintro _ _ _ rfl hq
  rw [eval_one ⟨hq,h⟩, eval_one ⟨hq,h'⟩]

theorem eqAt_algebraMap (h : x ∈ U) (h' : x ∈ U') (c : ℂ) :
    EqAt (algebraMap ℂ (Form X U) c) (algebraMap ℂ (Form X U') c) x := by
  rintro _ _ _ rfl hq
  rw [eval_algebraMap _ ⟨hq,h⟩, eval_algebraMap _ ⟨hq,h'⟩]

theorem EqAt.neg (h : α.EqAt β x) : (-α).EqAt (-β) x := by
  intro _ _ _ e hq
  simp [h e hq]

theorem EqAt.smul (h : α.EqAt β x) (c : ℂ) : (c • α).EqAt (c • β) x := by
  intro _ _ _ e hq
  simp [h e hq]

theorem EqAt.add {α' : Form X U} {β' : Form X U'} (h : α.EqAt β x) (h' : α'.EqAt β' x) :
    (α + α').EqAt (β + β') x := by
  intro _ _ _ e hq
  simp [h e hq, h' e hq]

theorem EqAt.sub {α' : Form X U} {β' : Form X U'} (h : α.EqAt β x) (h' : α'.EqAt β' x) :
    (α - α').EqAt (β - β') x := by
  intro _ _ _ e hq
  simp [h e hq, h' e hq]

theorem EqAt.mul {α' : Form X U} {β' : Form X U'} (h : α.EqAt β x) (h' : α'.EqAt β' x) :
    (α * α').EqAt (β * β') x := by
  intro _ _ _ e hq
  simp [h e hq, h' e hq]

/-- The form is zero at a point (automatically true off domain). -/
abbrev ZeroAt (α : Form X U) (x : X) : Prop := α.EqAt (0 : Form X U) x

theorem eqAt_zero_iff : α.EqAt (0 : Form X U') x ↔ α.ZeroAt x :=
  ⟨(·.trans eqAt_zero), (·.trans eqAt_zero)⟩

theorem zeroAt_of_notMem (h : x ∉ U) : α.ZeroAt x := by
  rintro _ _ _ rfl _
  rw [eval_zero, α.eval_invalid (fun hp => h hp.mem)]

theorem ZeroAt.eval_eq_zero (h : α.ZeroAt (p t)) : α.eval p t = 0 :=
  h.eval.trans (eval_zero ..)

/-! ## Pullback -/

section
variable (f : X → Y) (hf : SmoothOn f U) (hm : MapsTo f U V)

private def pull' (β : Form Y V) : Form X U :=
  ofEval (fun _ q => β.eval (f ∘ q)) (by
    refine ⟨?_,?_,?_⟩
    · exact fun hp => β.contDiffAt_eval (hp.map hf hm)
    · exact fun _ he => β.eval_congr (he.fun_comp f)
    · exact fun hp hg => β.eval_comp (hp.map hf hm) hg)

private theorem eval_pull' (β : Form Y V) (hp : Tests U p t) :
    (pull' f hf hm β).eval p t = β.eval (f ∘ p) t := by
  obtain ⟨_,q,g,hq,hg,rfl⟩ := hp.factor
  rw [eval_comp _ hq hg, pull', eval_ofEval _ _ hq, ← β.eval_comp (hq.map hf hm) hg]
  rfl

/-- Pullback of smooth forms. -/
def pull : Form Y V →ₐ[ℂ] Form X U where
  toFun := pull' f hf hm
  map_one' := by
    ext _ _ _ hp
    rw [eval_pull' _ _ _ _ hp, eval_one (hp.map hf hm), eval_one hp]
  map_mul' := by
    intro _ _
    ext _ _ _ hp
    simp [eval_pull' _ _ _ _ hp]
  map_zero' := by
    ext _ _ _ hp
    simp [eval_pull' _ _ _ _ hp]
  map_add' := by
    intro _ _
    ext _ _ _ hp
    simp [eval_pull' _ _ _ _ hp]
  commutes' := by
    intro _
    ext _ _ _ hp
    rw [eval_pull' _ _ _ _ hp, eval_algebraMap _ (hp.map hf hm), eval_algebraMap _ hp]

variable {f hf hm}

theorem eval_pull {β : Form Y V} (hp : Tests U p t) :
    (pull f hf hm β).eval p t = β.eval (f ∘ p) t :=
  eval_pull' _ hf hm _ hp

end

@[simp] theorem pull_id (α : Form X U) :
    pull id regOn_id (mapsTo_id _) α = α :=
  Form.ext fun _ _ _ hp => eval_pull hp

theorem pull_comp (g : Y → Z) (hg : SmoothOn g V) (mg : MapsTo g V W)
    (f : X → Y) (hf : SmoothOn f U) (mf : MapsTo f U V) (γ : Form Z W) :
    pull (g ∘ f) (hg.comp hf mf) (mg.comp mf) γ =
      pull f hf mf (pull g hg mg γ) := by
  ext _ _ _ hp
  rw [eval_pull hp, eval_pull hp, eval_pull (hp.map hf mf)]
  rfl

variable {f f' : X → Y} {hf : SmoothOn f U} {mf : MapsTo f U V}

theorem EqAt.pull {hf' : SmoothOn f' U'} {mf' : MapsTo f' U' V'}
    {β : Form Y V} {β' : Form Y V'} (h : β.EqAt β' (f x))
    (hx : x ∈ U) (hx' : x ∈ U') (he : f =ᶠ[𝓝 x] f') :
    (pull f hf mf β).EqAt (pull f' hf' mf' β') x := by
  rintro _ p _ rfl hp
  rw [eval_pull ⟨hp,hx⟩, eval_pull ⟨hp,hx'⟩,
    β'.eval_congr (he.symm.comp_tendsto hp.continuousAt.tendsto)]
  exact h.eval (p := f ∘ p)

theorem pull_congr {hf' : SmoothOn f' U} {mf' : MapsTo f' U V} (he : EqOn f f' U)
    (β : Form Y V) : pull f hf mf β = pull f' hf' mf' β :=
  ext_of_eqAt fun _ hx =>
    (EqAt.refl _ _).pull hx hx ((U.isOpen.eventually_mem hx).mono fun _ hy => he hy)

/-- Restriction. -/
@[expose] def restr (le : U ≤ U') : Form X U' →ₐ[ℂ] Form X U :=
  pull id regOn_id le

theorem eval_restr {le : U ≤ U'} (hp : Tests U p t) :
    (restr le β).eval p t = β.eval p t :=
  eval_pull hp

theorem restr_eqAt (le : U ≤ U') (β : Form X U') (hx : x ∈ U) :
    (restr le β).EqAt β x := by
  rintro _ _ _ rfl hp
  exact eval_restr ⟨hp,hx⟩

@[simp] theorem restr_refl (α : Form X U) : restr le_rfl α = α := pull_id α

@[simp] theorem restr_restr (le : U ≤ U') (le' : U' ≤ U'') (α : Form X U'') :
    restr le (restr le' α) = restr (le.trans le') α :=
  (pull_comp id regOn_id le' id regOn_id le α).symm

theorem restr_eq_restr (le : U'' ≤ U) (le' : U'' ≤ U') :
    restr le α = restr le' β ↔ ∀ x ∈ U'', α.EqAt β x := by
  constructor
  · intro e x hx
    exact (restr_eqAt le α hx).symm.trans (e.symm ▸ restr_eqAt le' β hx)
  · intro h
    exact ext_of_eqAt fun x hx =>
      ((restr_eqAt le α hx).trans (h x hx)).trans (restr_eqAt le' β hx).symm

theorem restr_eq_iff (le : U ≤ U') : restr le β = α ↔ ∀ x ∈ U, β.EqAt α x := by
  simpa only [restr_refl] using (restr_eq_restr (α := β) (β := α) le le_rfl)

theorem restr_pull (le : U' ≤ U) (β : Form Y V) :
    restr le (pull f hf mf β) = pull f (hf.mono le) (fun _ hx => mf (le hx)) β :=
  (pull_comp _ hf mf id regOn_id le β).symm

theorem pull_restr (le : V ≤ V') (β : Form Y V') :
    pull f hf mf (restr le β) = pull f hf (fun _ hx => le (mf hx)) β :=
  (pull_comp id regOn_id le _ hf mf β).symm

/-- Global pullback. -/
abbrev pullGlobal (f : X → Y) (hf : ∀ x, SmoothAt f x) : Form Y →ₐ[ℂ] Form X :=
  pull f (fun x _ => hf x) (fun _ _ => trivial)

theorem eval_pullGlobal {hg : ∀ x, SmoothAt f x} {β : Form Y} (hp : SmoothAt p t) :
    (pullGlobal f hg β).eval p t = β.eval (f ∘ p) t :=
  eval_pull (Tests.top hp)

/-! ## Local construction, gluing -/

theorem evalData_of_locally {a : ∀ n, (Cn n → X) → Cn n → Ext (Cn n)}
    (h : ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (β : Form X V),
      ∀ (n : ℕ) q s, Tests U q s → q s ∈ V → a n q s = β.eval q s) :
    EvalData U a where
  smooth hq := by
    obtain ⟨V,hV,β,e⟩ := h _ hq.mem
    apply (β.contDiffAt_eval ⟨hq.smoothAt,hV⟩).congr_of_eventuallyEq
    filter_upwards [hq.eventually,hq.continuousAt (V.isOpen.mem_nhds hV)]
    exact fun _ => e _ _ _
  congr hq he := by
    obtain ⟨V,hV,β,e⟩ := h _ hq.mem
    rw [e _ _ _ hq hV, e _ _ _ (hq.congr he) (he.self_of_nhds ▸ hV)]
    exact β.eval_congr he
  comp hq hg := by
    obtain ⟨V,hV,β,e⟩ := h _ hq.mem
    rw [e _ _ _ (hq.comp hg) hV, e _ _ _ hq hV]
    exact β.eval_comp ⟨hq.smoothAt,hV⟩ hg

/-- Glue compatible forms on a cover; no inclusions required. -/
theorem gluing {ι : Type*} {V : ι → Opens X} (a : ∀ i, Form X (V i))
    (cover : ∀ x ∈ U, ∃ i, x ∈ V i)
    (agree : ∀ i j x, x ∈ U → x ∈ V i → x ∈ V j → (a i).EqAt (a j) x) :
    ∃ α : Form X U, ∀ i x, x ∈ U → x ∈ V i → α.EqAt (a i) x := by
  classical
  choose i hi using cover
  let b (n) (q : Cn n → X) (s : Cn n) :=
    if h : q s ∈ U then (a (i _ h)).eval q s else 0
  have e (j) (n) (q : Cn n → X) (s) (h : Tests U q s) (hj : q s ∈ V j) :
      b n q s = (a j).eval q s :=
    (dite_eq_left h.mem).trans (agree _ j _ h.mem (hi _ h.mem) hj).eval
  have hb : EvalData U b :=
    evalData_of_locally fun x hx => ⟨_,hi x hx,a _,e _⟩
  refine ⟨ofEval b hb, ?_⟩
  rintro j x hx hj _ _ _ rfl h
  exact (eval_ofEval _ _ ⟨h,hx⟩).trans (e _ _ _ _ ⟨h,hx⟩ hj)

/-- To define a form by prescribing a unique value everywhere, it suffices to
check representability locally. -/
theorem exists_of_local (P : ∀ {V : Opens X}, X → Form X V → Prop)
    (iff_eqAt : ∀ {x}, x ∈ U → ∀ {V W}, x ∈ V → x ∈ W →
      ∀ {α : Form X V} {β : Form X W}, P x α → (P x β ↔ β.EqAt α x))
    (local_rep : ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (α : Form X V),
      ∀ y ∈ V, y ∈ U → P y α) :
    ∃ α : Form X U, ∀ x ∈ U, P x α := by
  choose V hV a ha using (fun x : U => local_rep x x.2)
  obtain ⟨α,hα⟩ := gluing a (fun x hx => ⟨⟨x,hx⟩,hV _⟩)
    (fun i j x hx hi hj => (iff_eqAt hx hj hi (ha j x hj hx)).mp (ha i x hi hx))
  exact ⟨α, fun x hx =>
    (iff_eqAt hx (hV ⟨x,hx⟩) hx (ha _ x (hV _) hx)).mpr (hα _ x hx (hV _))⟩

theorem gluing_restr {ι : Type*} {V : ι → Opens X} (a : ∀ i, Form X (V i))
    (le : ∀ i, V i ≤ U) (cover : ∀ x ∈ U, ∃ i, x ∈ V i)
    (agree : ∀ i j, restr inf_le_left (a i) = restr inf_le_right (a j)) :
    ∃ α : Form X U, ∀ i, restr (le i) α = a i := by
  obtain ⟨α,h⟩ := gluing a cover (fun i j x _ hi hj =>
    (restr_eq_restr _ _).mp (agree i j) x ⟨hi,hj⟩)
  exact ⟨α, fun i => (restr_eq_iff _).mpr (fun x hx => h i x (le i hx) hx)⟩

theorem ext_restr {α β : Form X U}
    (h : ∀ x ∈ U, ∃ (V : Opens X) (_ : x ∈ V) (le : V ≤ U), restr le α = restr le β) :
    α = β := by
  refine ext_of_eqAt fun x hx => ?_
  obtain ⟨V,hV,le,e⟩ := h x hx
  exact (restr_eq_restr _ _).mp e x hV

end Form
end OAI.NumberTheory.Transcendence.Analytic
