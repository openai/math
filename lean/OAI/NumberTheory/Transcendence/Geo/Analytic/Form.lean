module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.Models
public import OAI.NumberTheory.Transcendence.Geo.Analytic.ExtD

/-! # Smooth complex differential forms on plot spaces

`Form X U` is the total space of forms (all degrees at once) on an
open set. Even on singular spaces we ask to be able to evaluate
on every smooth plot, compatibly with reparametrization. Degrees
are allowed to range arbitrarily high, i.e. this is a product rather
than direct sum if the dimension isn't bounded. For a complex
manifold this amounts to the usual description in charts.

Use `α.eval p t` for evaluation on a plot. The validity condition
is `Tests U p t` (near `t`, the plot is smooth with image in `U`).
Invalid evaluations are defined to be zero. Coordinates in any
real finite-dimensional model may be used; for constructing forms
or testing equality it suffices to consider plots with coordinate
domain.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

variable {X : Type*} [TopologicalSpace X] [Plots X]
  {Y : Type*} [TopologicalSpace Y] [Plots Y]
  {Z : Type*} [TopologicalSpace Z] [Plots Z] {U U' : Opens X} {V : Opens Y}

/-- Validity condition for testing a form on a plot. -/
structure Tests (U : Opens X) (p : Y → X) (t : Y) : Prop where
  smoothAt : SmoothAt p t
  mem : p t ∈ U

namespace Tests

variable {p p' : Y → X} {t : Y}

theorem continuousAt (h : Tests U p t) : ContinuousAt p t := h.smoothAt.continuousAt

theorem eventually (h : Tests U p t) : ∀ᶠ s in 𝓝 t, Tests U p s := by
  filter_upwards [h.smoothAt.eventually, h.continuousAt (U.isOpen.mem_nhds h.mem)]
  exact fun _ h₁ h₂ => ⟨h₁,h₂⟩

theorem mono (h : Tests U p t) (le : U ≤ U') : Tests U' p t :=
  ⟨h.smoothAt, le h.mem⟩

theorem congr (h : Tests U p t) (he : p =ᶠ[𝓝 t] p') : Tests U p' t :=
  ⟨h.smoothAt.congr he, he.self_of_nhds ▸ h.mem⟩

theorem comp {g : Z → Y} {s : Z} (h : Tests U p (g s)) (hg : SmoothAt g s) :
    Tests U (p ∘ g) s :=
  ⟨h.smoothAt.comp hg, h.mem⟩

theorem map {q : Z → Y} {s : Z} (h : Tests V q s)
    (hp : SmoothOn p V) (hm : MapsTo p V U) : Tests U (p ∘ q) s :=
  ⟨(hp h.mem).comp h.smoothAt, hm h.mem⟩

theorem top (hp : SmoothAt p t) : Tests ⊤ p t := ⟨hp, trivial⟩

protected theorem id {x : X} (hx : x ∈ U) : Tests U id x := ⟨regAt_id,hx⟩

theorem const {x : X} (hx : x ∈ U) : Tests U (fun _ => x) t := ⟨regAt_const,hx⟩

end Tests

/-! ## Implementation and constructor -/

/-- Conditions to prescribe the form by a formula on plots. -/
structure EvalData (U : Opens X) (a : ∀ n, (Cn n → X) → Cn n → Ext (Cn n)) : Prop where
  smooth {n : ℕ} {p} {t : Cn n} (hp : Tests U p t) : ContDiffAt ℝ ∞ (a n p) t
  congr {n : ℕ} {p p'} {t : Cn n} (hp : Tests U p t) (he : p =ᶠ[𝓝 t] p') :
    a n p t = a n p' t
  comp {m n : ℕ} {p : Cn n → X} {g : Cn m → Cn n} {s}
      (hp : Tests U p (g s)) (hg : SmoothAt g s) :
    a m (p ∘ g) s = Ext.pull (fderiv ℝ g s) (a n p (g s))

private abbrev Assign (U : Opens X) :=
  ∀ n (p : Cn n → X) (t : Cn n), PLift (Tests U p t) → Ext (Cn n)

private def forms (U : Opens X) : Subalgebra ℂ (Assign U) where
  carrier := {b | ∃ a, EvalData U a ∧ b = fun n p t _ => a n p t}
  algebraMap_mem' c := by
    refine ⟨fun _ _ _ => algebraMap ℂ _ c, ⟨?_,?_,?_⟩,rfl⟩
    · intros; exact contDiffAt_const
    · intros; rfl
    · intros; simp
  mul_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨fun n p t => a n p t * b n p t, ⟨?_,?_,?_⟩,rfl⟩
    · exact fun h => (ha.smooth h).mul (hb.smooth h)
    · exact fun h he => congrArg₂ _ (ha.congr h he) (hb.congr h he)
    · intro _ _ _ _ _ h hg
      rw [ha.comp h hg, hb.comp h hg, map_mul]
  add_mem' := by
    rintro _ _ ⟨a,ha,rfl⟩ ⟨b,hb,rfl⟩
    refine ⟨fun n p t => a n p t + b n p t, ⟨?_,?_,?_⟩,rfl⟩
    · exact fun h => (ha.smooth h).add (hb.smooth h)
    · exact fun h he => congrArg₂ _ (ha.congr h he) (hb.congr h he)
    · intro _ _ _ _ _ h hg
      rw [ha.comp h hg, hb.comp h hg, map_add]

/-- Smooth complex forms of mixed degree. -/
def Form (X : Type*) [TopologicalSpace X] [Plots X] (U : Opens X := ⊤) :=
  ↥(forms U)

namespace Form

@[no_expose] instance : Ring (Form X U) := inferInstanceAs (Ring (forms U))

@[no_expose] instance : Algebra ℂ (Form X U) := inferInstanceAs (Algebra ℂ (forms U))

def ofEval (a : ∀ n, (Cn n → X) → Cn n → Ext (Cn n)) (h : EvalData U a) : Form X U :=
  ⟨_, a, h, rfl⟩

private def smallEval {n : ℕ} {p : Cn n → X} {t : Cn n} (h : Tests U p t) :
    Form X U →ₐ[ℂ] Ext (Cn n) where
  toFun α := α.1 n p t ⟨h⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

private theorem exists_data (α : Form X U) :
    ∃ a, EvalData U a ∧ ∀ {n p t} (h : Tests U p t), smallEval h α = a n p t := by
  obtain ⟨_,a,ha,rfl⟩ := α
  exact ⟨a,ha,fun _ => rfl⟩

/-! ## Evaluation -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Plots F] [IsSmoothModel F] {p p' : E → X} {t : E}

omit [FiniteDimensional ℝ E] in
private theorem split_tests (S : CnSplit E) (h : Tests U p t) :
    Tests U (p ∘ S.proj) (S.inc t) :=
  Tests.comp ((S.proj_inc t).symm ▸ h) (smoothAt_clm _)

/-- Evaluation as an algebra homomorphism. -/
def evalHom (h : Tests U p t) : Form X U →ₐ[ℂ] Ext E :=
  let S := CnSplit.ofFiniteDimensional E
  (Ext.pull S.inc).comp (smallEval (split_tests S h))

open Classical in
/-- Value on a test plot at a point. Zero out of domain. -/
def eval (α : Form X U) (p : E → X) (t : E) : Ext E :=
  if h : Tests U p t then evalHom h α else 0

variable (α : Form X U)

@[simp] theorem evalHom_apply (h : Tests U p t) : evalHom h α = α.eval p t :=
  by rw [eval, dite_eq_left h]

theorem eval_invalid (h : ¬ Tests U p t) : α.eval p t = 0 := dite_eq_right h

private theorem eval_factor {n : ℕ} {q : Cn n → X} {f : E → Cn n}
    (hq : Tests U q (f t)) (hf : SmoothAt f t) (he : q ∘ f =ᶠ[𝓝 t] p) :
    α.eval p t = Ext.pull (fderiv ℝ f t) (smallEval hq α) := by
  let S := CnSplit.ofFiniteDimensional E
  have h := (hq.comp hf).congr he
  rw [← evalHom_apply α h]
  change Ext.pull S.inc (smallEval (split_tests S h) α) = _
  obtain ⟨a,ha,ea⟩ := α.exists_data
  have hq' : Tests U q ((f ∘ S.proj) (S.inc t)) := by simpa using hq
  have hf' : SmoothAt f (S.proj (S.inc t)) := by simpa using hf
  have he' : p ∘ S.proj =ᶠ[𝓝 (S.inc t)] q ∘ f ∘ S.proj :=
    he.symm.comp_tendsto (by
      simpa using (S.proj.continuous.continuousAt (x := S.inc t)).tendsto)
  rw [ea, ea, ha.congr (split_tests S h) he', ha.comp hq' (hf'.comp (smoothAt_clm _)),
    fderiv_comp _ hf'.differentiableAt S.proj.differentiableAt, S.proj.fderiv,
    ← AlgHom.comp_apply, ← Ext.pull_comp, Function.comp_apply, S.proj_inc]
  rw [show ((fderiv ℝ f t).comp S.proj).comp S.inc = fderiv ℝ f t by ext; simp]

private theorem eval_small {n : ℕ} {q : Cn n → X} {s} (h : Tests U q s) :
    α.eval q s = smallEval h α := by
  simpa using α.eval_factor (t := s) (f := id) h regAt_id (p := q) .rfl

theorem eval_ofEval (a) (ha : EvalData U a) {n : ℕ} {q : Cn n → X} {s} (h : Tests U q s) :
    (ofEval a ha).eval q s = a n q s := (ofEval a ha).eval_small h

@[ext] theorem ext {α β : Form X U}
    (h : ∀ (n : ℕ) (q : Cn n → X) (s : Cn n), Tests U q s → α.eval q s = β.eval q s) :
    α = β := by
  apply Subtype.ext
  funext n q s hs
  have := h n q s hs.down
  rw [α.eval_small hs.down, β.eval_small hs.down] at this
  exact this

/-- Evaluation given a plot factorization. -/
theorem eval_of_comp {q : F → X} {f : E → F}
    (hq : Tests U q (f t)) (hf : SmoothAt f t) (he : q ∘ f =ᶠ[𝓝 t] p) :
    α.eval p t = Ext.pull (fderiv ℝ f t) (α.eval q (f t)) := by
  let S := CnSplit.ofFiniteDimensional F
  have h : (q ∘ S.proj) ∘ (S.inc ∘ f) =ᶠ[𝓝 t] p := by
    filter_upwards [he] with u hu
    simpa using hu
  rw [α.eval_factor (f := S.inc ∘ f) (t := t) (split_tests S hq) ((smoothAt_clm S.inc).comp hf) h,
    (S.inc.hasFDerivAt.comp _ hf.differentiableAt.hasFDerivAt).fderiv,
    Ext.pull_comp, ← α.evalHom_apply hq]
  rfl

theorem eval_comp {q : F → X} {f : E → F} (hq : Tests U q (f t)) (hf : SmoothAt f t) :
    α.eval (q ∘ f) t = Ext.pull (fderiv ℝ f t) (α.eval q (f t)) :=
  α.eval_of_comp hq hf .rfl

theorem eval_congr (he : p =ᶠ[𝓝 t] p') : α.eval p t = α.eval p' t := by
  by_cases h : Tests U p t
  · simpa using (α.eval_of_comp (t := t) (f := id) h regAt_id he).symm
  · rw [α.eval_invalid h, α.eval_invalid (fun h' => h (h'.congr he.symm))]

open OAI.NumberTheory.Transcendence.Analytic in
theorem contDiffAt_eval (h : Tests U p t) : ContDiffAt ℝ ∞ (α.eval p) t := by
  let S := CnSplit.ofFiniteDimensional E
  obtain ⟨a,ha,ea⟩ := α.exists_data
  refine (((ha.smooth (split_tests S h)).comp t
    S.inc.contDiff.contDiffAt).post_linear (Ext.pull S.inc)).congr_of_eventuallyEq ?_
  filter_upwards [h.eventually] with s hs
  simp only [Function.comp_apply]
  rw [← ea (split_tests S hs), ← α.evalHom_apply hs]
  rfl

theorem differentiableAt_eval (h : Tests U p t) : DifferentiableAt ℝ (α.eval p) t :=
  (α.contDiffAt_eval h).differentiableAt (by simp)

/-- Even if the test space isn't itself a complex coordinate space, one can
factor through such a test. Useful to prove evaluation formulas after
constructing via `ofEval`. -/
theorem _root_.OAI.NumberTheory.Transcendence.Analytic.Tests.factor (h : Tests U p t) :
    ∃ (n : ℕ) (q : Cn n → X) (f : E → Cn n), Tests U q (f t) ∧ SmoothAt f t ∧ p = q ∘ f :=
  let S := CnSplit.ofFiniteDimensional E
  ⟨_, _, S.inc, split_tests S h, smoothAt_clm _, by ext; simp⟩

/-- `ofEval` completely describes forms. -/
theorem evalData : EvalData U (fun _ => α.eval) where
  smooth := α.contDiffAt_eval
  congr _ := α.eval_congr
  comp := α.eval_comp

theorem ofEval_eval : ofEval _ α.evalData = α :=
  Form.ext fun _ _ _ h => eval_ofEval _ _ h

/-! ### Algebra -/

@[simp] theorem eval_algebraMap (c : ℂ) (h : Tests U p t) :
    (algebraMap ℂ (Form X U) c).eval p t = algebraMap ℂ _ c := by
  rw [← evalHom_apply _ h, AlgHom.commutes]

@[simp] theorem eval_one (h : Tests U p t) : (1 : Form X U).eval p t = 1 := by
  rw [← evalHom_apply _ h, map_one]

section
variable (β : Form X U) (p : E → X) (t : E)

@[simp] theorem eval_mul : (α * β).eval p t = α.eval p t * β.eval p t := by
  by_cases h : Tests U p t
  · simp only [← evalHom_apply _ h, map_mul]
  · simp [eval_invalid _ h]

/-- Evaluation as a linear map; no validity hypothesis needed. -/
def evalLinear (U : Opens X) (p : E → X) (t : E) : Form X U →ₗ[ℂ] Ext E where
  toFun α := α.eval p t
  map_add' α β := by
    by_cases h : Tests U p t
    · simp only [← evalHom_apply _ h, map_add]
    · simp [eval_invalid _ h]
  map_smul' c α := by
    by_cases h : Tests U p t
    · simp only [← evalHom_apply _ h, map_smul, RingHom.id_apply]
    · simp [eval_invalid _ h]

@[simp] theorem evalLinear_apply : evalLinear U p t α = α.eval p t := by rfl

@[simp] theorem eval_zero : (0 : Form X U).eval p t = 0 :=
  map_zero (evalLinear U p t)

@[simp] theorem eval_add : (α + β).eval p t = α.eval p t + β.eval p t :=
  map_add (evalLinear U p t) _ _

@[simp] theorem eval_neg : (-α).eval p t = -α.eval p t :=
  map_neg (evalLinear U p t) _

@[simp] theorem eval_sub : (α - β).eval p t = α.eval p t - β.eval p t :=
  map_sub (evalLinear U p t) _ _

@[simp] theorem eval_smul {R : Type*} [SMul R (Form X U)] [SMul R (Ext E)]
    [LinearMap.CompatibleSMul (Form X U) (Ext E) R ℂ] (c : R) :
    (c • α).eval p t = c • α.eval p t :=
  (evalLinear U p t).map_smul_of_tower _ _

@[simp] theorem eval_sum {ι : Type*} (s : Finset ι) (a : ι → Form X U) :
    (∑ i ∈ s, a i).eval p t = ∑ i ∈ s, (a i).eval p t :=
  map_sum (evalLinear U p t) _ _

end

@[simp] theorem eval_pow (n : ℕ) (h : Tests U p t) :
    (α ^ n).eval p t = (α.eval p t) ^ n := by
  simp only [← evalHom_apply _ h, map_pow]

instance [IsEmpty (↥U)] : Subsingleton (Form X U) :=
  ⟨fun _ _ => ext fun _ _ _ h => isEmptyElim (⟨_,h.mem⟩ : U)⟩

instance : Subsingleton (Form X ⊥) :=
  ⟨fun _ _ => ext fun _ _ _ h => False.elim h.mem⟩

instance [Nonempty (↥U)] : Nontrivial (Form X U) :=
  (evalHom (Tests.const (t := (0 : ℝ)) (Classical.arbitrary U).property)).toRingHom.domain_nontrivial

instance (priority := high) [IsEmpty X] : Subsingleton (Form X U) :=
  ⟨fun _ _ => ext fun _ q s _ => isEmptyElim (q s)⟩

instance (priority := high) [Nonempty X] : Nontrivial (Form X) := by
  let : Nonempty (↥(⊤ : Opens X)) := ⟨⟨Classical.arbitrary X,trivial⟩⟩
  infer_instance

end Form
end OAI.NumberTheory.Transcendence.Analytic
