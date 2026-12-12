module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormCx
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormHomotopy
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! # Averaging smooth forms

Averaging a 1-parameter family of forms over the unit interval is a chain map, homotopic
to restriction at 1. Consequently for smooth actions of tori the invariant forms already
calculate the smooth cohomology. On a homogeneous space, these forms are closed.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

namespace Form
variable {X : Type*} [TopologicalSpace X] [Plots X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [Plots E] [IsSmoothModel E]

private def timeForm : Form (ℝ × X) :=
  ofFun (fun p => p.1) (fun _ _ => regAt_fst.ofReal)

private lemma prism : Cylinder (⊤ : Opens X) ⊤ 0 1 id :=
  fun _ _ _ _ => Tests.id trivial

@[expose] def timeSlice (t : ℝ) : Form (ℝ × X) →ₐ[ℂ] Form X :=
  pull (Prod.mk t) (fun _ _ => regAt_const.prodMk regAt_id) (fun _ _ => trivial)

@[simp] lemma d_timeSlice (t : ℝ) (α : Form (ℝ × X)) :
    d (timeSlice t α) = timeSlice t (d α) := d_pull α

set_option backward.isDefEq.respectTransparency.types false in
private lemma slice_timeForm (t : ℝ) :
    timeSlice (X := X) t timeForm = algebraMap ℂ _ t := by
  rw [timeSlice, timeForm, pull_ofFun]
  exact ofFun_const (X := X) (U := ⊤) t

/-- Average across `[0,1]`. -/
def unitAverage : Form (ℝ × X) →ₗ[ℂ] Form X :=
  prism.K.comp (LinearMap.mulLeft ℂ (d timeForm))

lemma HasDeg.unitAverage {n : ℤ} {α : Form (ℝ × X)} (h : α.HasDeg n) :
    (unitAverage α).HasDeg n := by
  have ht : (Form.d timeForm : Form (ℝ × X)).HasDeg 1 := (hasDeg_ofFun _).d
  simpa [Form.unitAverage] using prism.hasDeg_K (ht.mul h)

def unitAverageK : Form (ℝ × X) →ₗ[ℂ] Form X :=
  prism.K.comp (LinearMap.mulLeft ℂ timeForm)

lemma unitAverage_homotopy (α : Form (ℝ × X)) :
    unitAverage α + unitAverageK (d α) + d (unitAverageK α) = timeSlice 1 α := by
  have e := prism.K_d (timeForm * α)
  change _ = timeSlice 1 _ - timeSlice 0 _ at e
  have st : sign (X := ℝ × X) timeForm = timeForm := sign_ofFun _
  rw [map_mul (timeSlice _),map_mul (timeSlice _),slice_timeForm,slice_timeForm,Complex.ofReal_one,
    Complex.ofReal_zero,map_one,map_zero,one_mul,zero_mul,sub_zero,
    d_mul,st,map_add] at e
  exact e

@[simp] lemma d_unitAverage (α : Form (ℝ × X)) :
    d (unitAverage α) = unitAverage (d α) := by
  have e := congrArg d (unitAverage_homotopy α)
  rw [map_add,d_d,add_zero,map_add,d_timeSlice,← unitAverage_homotopy,d_d,map_zero,add_zero] at e
  exact add_right_cancel e

lemma cls_unitAverage (m : ℤ) {α : Form (ℝ × X)} (h : d α = 0) :
    cls m (unitAverage α) = cls m (timeSlice 1 α) := by
  rw [← unitAverage_homotopy,h,map_zero,add_zero,
      cls_add m (by simp [h]) (d_d _),cls_d,add_zero]

omit [Plots E] [IsSmoothModel E] in
private lemma dt (L : Cov (ℝ × E)) (hl : ∀ p, L p = p.1) (w : Ext (ℝ × E)) :
    Ext.coeffDt (Ext.ι L * w) = Ext.slice w := by
  have e : L.comp (ContinuousLinearMap.inr ℝ ℝ E) = 0 := by ext; simp [hl]
  simp [Ext.coeffDt, Ext.contract_mul, hl, Ext.slice, e]

set_option backward.isDefEq.respectTransparency.types false in
lemma eval_unitAverage (α : Form (ℝ × X)) {p : E → X} {x : E} (hp : Tests ⊤ p x) :
    (unitAverage α).eval p x = ∫ t in (0:ℝ)..1, (timeSlice t α).eval p x := by
  change (prism.K (d timeForm * α)).eval p x = _
  rw [prism.eval_K _ hp, Ext.transgress]
  apply intervalIntegral.integral_congr
  intro t ht
  beta_reduce
  change _ = (prism.atTime ht α).eval p x
  rw [prism.eval_atTime _ hp ht, eval_mul, timeForm, eval_d_ofFun (prism.tests hp ht)]
  let L := Complex.ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ E)
  change Ext.coeffDt (Ext.ι (fderiv ℝ L _) * _) = _
  rw [L.fderiv]
  exact dt L (fun _ => rfl) _

end Form

/-- Smooth additive action by a vector space. -/
structure Velocity (E : Type*) [NormedAddCommGroup E] [Plots E]
    (X : Type*) [TopologicalSpace X] [Plots X] where
  act : E → X → X
  smoothAt {p} : SmoothAt (Function.uncurry act) p
  act_zero (x : X) : act 0 x = x
  act_add (u w : E) (x : X) : act (u+w) x = act u (act w x)

namespace Velocity

open Form

variable {X : Type*} [TopologicalSpace X] [Plots X] {E : Type*} [NormedAddCommGroup E] [Plots E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [Plots F] [IsSmoothModel F]
  (V : Velocity E X) {α β : Form X} {u : E} {p : F → X} {x : F}

@[expose] def Period (u : E) : Prop := ∀ x, V.act u x = x

lemma smoothAct (u : E) : SmoothOn (V.act u) univ :=
  fun _ _ => V.smoothAt.comp (regAt_const.prodMk regAt_id)

@[expose] def shift (u : E) : Form X →ₐ[ℂ] Form X :=
  pull _ (V.smoothAct u) (fun _ _ => trivial)

set_option backward.isDefEq.respectTransparency.types false in
lemma shift_add (u w : E) (α : Form X) :
    V.shift (u+w) α = V.shift u (V.shift w α) := by
  unfold shift
  rw [← pull_comp, add_comm]
  exact pull_congr (fun _ _ => V.act_add ..) α

lemma shift_period (h : V.Period u) (α : Form X) : V.shift u α = α := by
  refine Eq.trans ?_ (pull_id α)
  exact pull_congr (fun x _ => h x) α

@[simp] lemma shift_zero (α : Form X) : V.shift 0 α = α :=
  V.shift_period V.act_zero α

lemma eval_shift (u : E) (α : Form X) (hp : Tests ⊤ p x) :
    (V.shift u α).eval p x = α.eval (V.act u ∘ p) x :=
  eval_pull hp

@[expose] def Invariant (α : Form X) : Prop := ∀ u, V.shift u α = α

lemma invariant_one : V.Invariant 1 := fun _ => map_one _

variable {V}

lemma Invariant.mul (h : V.Invariant α) (g : V.Invariant β) :
    V.Invariant (α * β) := fun u => by rw [map_mul,h u,g u]


lemma Invariant.sub (h : V.Invariant α) (g : V.Invariant β) :
    V.Invariant (α - β) := fun u => by rw [map_sub,h u,g u]

lemma Invariant.smul (h : V.Invariant α) (c : ℂ) :
    V.Invariant (c • α) := fun u => by rw [map_smul,h u]

lemma invariant_sum {ι : Type*} {s : Finset ι} {a : ι → Form X}
    (h : ∀ i ∈ s, V.Invariant (a i)) : V.Invariant (∑ i ∈ s, a i) := by
  intro u; rw [map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi u)

variable (V) [NormedSpace ℝ E] [IsSmoothModel E]

private def sweep (u : E) : Form X →ₐ[ℂ] Form (ℝ × X) :=
  pull (fun p => V.act (p.1 • u) p.2)
    (fun _ _ => V.smoothAt.comp ((regAt_fst.smul regAt_const).prodMk regAt_snd))
    (fun _ _ => trivial)

set_option backward.isDefEq.respectTransparency.types false in
private lemma slice_sweep (u : E) (α : Form X) (t : ℝ) :
    timeSlice t (V.sweep u α) = V.shift (t • u) α := by
  rw [timeSlice,sweep,← pull_comp]; rfl

private lemma d_sweep (u : E) (α : Form X) :
    d (V.sweep u α) = V.sweep u (d α) := d_pull α

def average (u : E) : Form X →ₗ[ℂ] Form X :=
  unitAverage.comp (V.sweep u).toLinearMap

private lemma avg_def (u : E) (α : Form X) :
    V.average u α = unitAverage (V.sweep u α) := rfl

lemma d_average (u : E) (α : Form X) :
    d (V.average u α) = V.average u (d α) := by
  simp [avg_def,d_sweep]


lemma hasDeg_average (u : E) {n : ℤ} (h : α.HasDeg n) : (V.average u α).HasDeg n := by
  rw [avg_def,sweep]
  exact (h.pull _ _).unitAverage

lemma cls_average (m : ℤ) (h : V.Period u) (hd : d α = 0) :
    cls m (V.average u α) = cls m α := by
  rw [avg_def, cls_unitAverage m (by simp [d_sweep,hd]), slice_sweep, one_smul, V.shift_period h]

lemma eval_average (u : E) (α : Form X) (hp : Tests ⊤ p x) :
    (V.average u α).eval p x = ∫ t in (0:ℝ)..1, (V.shift (t • u) α).eval p x := by
  simp [avg_def, eval_unitAverage _ hp, slice_sweep]

lemma eval_shift_average (u w : E) (α : Form X) (hp : Tests ⊤ p x) :
    (V.shift w (V.average u α)).eval p x =
      ∫ t in (0:ℝ)..1, (V.shift (w + t • u) α).eval p x := by
  rw [eval_shift _ _ _ hp, eval_average _ _ _ (hp.map (V.smoothAct w) (fun _ _ => trivial))]
  simp only [shift_add, eval_shift _ _ _ hp]

lemma shift_average (u w : E) (α : Form X) :
    V.shift w (V.average u α) = V.average u (V.shift w α) := by
  ext _ _ _ hp
  rw [eval_shift_average _ _ _ _ hp, eval_average _ _ _ hp]
  simp only [← shift_add, add_comm w]


lemma shift_average_period (h : V.Period u) (α : Form X) (s : ℝ) :
    V.shift (s • u) (V.average u α) = V.average u α := by
  ext _ q y hp
  rw [eval_shift_average _ _ _ _ hp, eval_average _ _ _ hp]
  simp only [← add_smul]
  let f (t : ℝ) := (V.shift (t • u) α).eval q y
  have hf : Function.Periodic f 1 := fun t => by simp [f,add_smul,shift_add,V.shift_period h]
  rw [intervalIntegral.integral_comp_add_left f,add_zero,hf.intervalIntegral_add_eq s 0, zero_add]

lemma average_invariant (u : E) (h : V.Invariant α) : V.average u α = α := by
  ext _ _ _ hp
  simp [eval_average _ _ _ hp, h _]

private lemma iterate (l : List E) (h : ∀ u ∈ l, V.Period u) :
    ∃ P : Form X →ₗ[ℂ] Form X, (∀ u ∈ l, ∀ (s : ℝ) α, V.shift (s • u) (P α) = P α) ∧
      (∀ α, d (P α) = P (d α)) ∧
      (∀ α n, α.HasDeg n → (P α).HasDeg n) ∧
      (∀ α m, d α = 0 → cls m (P α) = cls m α) ∧
      (∀ α, V.Invariant α → P α = α) := by
  induction l with
  | nil => exact ⟨LinearMap.id, by simp⟩
  | cons u l ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at h ⊢
    obtain ⟨P,hs,hd,he,hc,hi⟩ := ih h.2
    refine ⟨(V.average u).comp P, ⟨fun s α => V.shift_average_period h.1 _ _,?_⟩,?_,?_,?_,?_⟩

    · exact fun w hw s α => by rw [LinearMap.comp_apply,shift_average,hs w hw]
    · intro α; simp only [LinearMap.comp_apply,d_average,hd]
    · exact fun α n ha => V.hasDeg_average _ (he α n ha)
    · intro α m ha
      rw [LinearMap.comp_apply,V.cls_average _ h.1 (by simp [hd,ha]),hc α m ha]
    · intro α ha
      rw [LinearMap.comp_apply,hi α ha,V.average_invariant _ ha]

@[expose] def Full : Prop :=
  Submodule.span ℝ {u | V.Period u} = ⊤

variable [FiniteDimensional ℝ E]

theorem exists_projection (h : V.Full) :
    ∃ P : Form X →ₗ[ℂ] Form X, (∀ α, V.Invariant (P α)) ∧
      (∀ α, d (P α) = P (d α)) ∧
      (∀ α n, α.HasDeg n → (P α).HasDeg n) ∧
      (∀ α m, d α = 0 → cls m (P α) = cls m α) ∧
      (∀ α, V.Invariant α → P α = α) := by

  unfold Full at h
  have fg : (Submodule.span ℝ {u | V.Period u}).FG := by rw [h]; exact Module.Finite.fg_top
  obtain ⟨s,hp,hs⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp fg
  obtain ⟨P,hi,hP⟩ := V.iterate s.toList fun _ hu => hp (Finset.mem_toList.mp hu)
  refine ⟨P, fun α u => ?_, hP⟩
  have hu : u ∈ Submodule.span ℝ (s : Set E) := by rw [← hs,h]; trivial
  suffices ∀ t : ℝ, V.shift (t • u) (P α) = P α by simpa using this 1
  induction hu using Submodule.span_induction with
  | mem w hw => exact fun t => hi w (Finset.mem_toList.mpr hw) t α
  | zero => simp
  | add _ _ _ _ ha hb => intro; rw [smul_add,shift_add,hb,ha]
  | smul _ _ _ ha => intro; rw [smul_smul,ha]

/-- The invariant forms already generate smooth cohomology. -/
theorem exists_invariant {m : ℤ} (h : V.Full) (c : (cx X).H m) :
    ∃ α : Form X, V.Invariant α ∧ α.HasDeg m ∧ d α = 0 ∧ cls m α = c := by
  obtain ⟨α,ha,hd,rfl⟩ := cls_surj c
  obtain ⟨P,hi,hPd,hPe,hc,_⟩ := V.exists_projection h
  exact ⟨P α,hi _,hPe _ _ ha,by simp [hPd,hd],hc _ _ hd⟩

@[expose] def orbit (o : X) (u : E) := V.act u o

@[expose] def Homogeneous (o : X) : Prop :=
  ∀ x, ∃ s, SmoothAt s x ∧ V.orbit o ∘ s =ᶠ[𝓝 x] id


omit [NormedSpace ℝ E] [IsSmoothModel E] [FiniteDimensional ℝ E] in
lemma testOrbit (o : X) (u : E) : Tests ⊤ (V.orbit o) u :=
  ⟨V.smoothAt.comp (regAt_id.prodMk regAt_const),trivial⟩

/-- Read the form in orbit coordinates at zero. -/
@[expose] def symbol (o : X) : Form X →ₐ[ℂ] Ext E :=
  evalHom (V.testOrbit o 0)

lemma symbol_apply (o : X) (α : Form X) :
    V.symbol o α = α.eval (V.orbit o) 0 := by simp [symbol]

lemma symbol_deg (o : X) {m : ℤ} (h : α.HasDeg m) :
    (V.symbol o α).HasDeg m := by rw [symbol_apply]; exact h.eval _ _

lemma eval_shift_orbit (o : X) (u : E) (α : Form X) (w : E) :
    (V.shift u α).eval (V.orbit o) w = α.eval (V.orbit o) (u+w) := by
  have e : V.act u ∘ V.orbit o = V.orbit o ∘ (u + ·) :=
    funext fun _ => (V.act_add _ _ _).symm
  rw [eval_shift _ _ _ (V.testOrbit o w),e,
    α.eval_comp (V.testOrbit o _) (regAt_const.add regAt_id),
    (show fderiv ℝ (u + ·) w = ContinuousLinearMap.id ℝ E from
      ((hasFDerivAt_id w).const_add u).fderiv),Ext.pull_id]
  rfl

variable {V} {o : X}

lemma Invariant.eval_orbit (h : V.Invariant α) (o : X) (u : E) :
    α.eval (V.orbit o) u = V.symbol o α := by
  simpa [h u,symbol_apply] using (V.eval_shift_orbit o u α 0).symm

namespace Homogeneous
variable (H : V.Homogeneous o)
include H

lemma ext_orbit (h : ∀ u, α.eval (V.orbit o) u = β.eval (V.orbit o) u) :
    α = β := by
  ext _ q y hq
  obtain ⟨s,hs,he⟩ := H (q y)
  have hsq := hs.comp hq.smoothAt
  have he' : V.orbit o ∘ (s ∘ q) =ᶠ[𝓝 y] q :=
    he.comp_tendsto hq.smoothAt.continuousAt
  rw [← α.eval_congr he', ← β.eval_congr he',
    α.eval_comp (V.testOrbit _ _) hsq, β.eval_comp (V.testOrbit _ _) hsq,h]

lemma invariant_of_orbit_const {v : Ext E} (h : ∀ u, α.eval (V.orbit o) u = v) :
    V.Invariant α := fun u => H.ext_orbit fun _ => by rw [eval_shift_orbit,h,h]

lemma ext_symbol (ha : V.Invariant α) (hb : V.Invariant β)
    (e : V.symbol o α = V.symbol o β) :
    α = β := H.ext_orbit fun _ => by rw [ha.eval_orbit,hb.eval_orbit,e]

lemma closed (h : V.Invariant α) : d α = 0 := by
  refine H.ext_orbit fun u => ?_
  rw [eval_zero,α.eval_d (V.testOrbit o u),funext (h.eval_orbit o),Ext.d_const]


lemma ext_cls (full : V.Full) {m : ℤ} (ha : V.Invariant α) (hb : V.Invariant β)
    (da : α.HasDeg m) (db : β.HasDeg m) (e : cls m α = cls m β) :
    α = β := by
  obtain ⟨γ,_,hγ⟩ := (cls_eq_cls da db (H.closed ha) (H.closed hb)).mp e
  obtain ⟨P,hi,hd,_,_,hr⟩ := V.exists_projection full
  have := H.closed (hi γ)
  rwa [hd,hγ,hr _ (ha.sub hb),sub_eq_zero] at this

theorem existsUnique (full : V.Full) {m : ℤ} (c : (cx X).H m) :
    ∃! α : Form X, V.Invariant α ∧ α.HasDeg m ∧ cls m α = c := by
  obtain ⟨α,ha,da,_,rfl⟩ := V.exists_invariant full c
  exact ⟨α,⟨ha,da,rfl⟩,fun _ ⟨hb,db,e⟩ => H.ext_cls full hb ha db da e⟩

end Homogeneous
end Velocity
end OAI.NumberTheory.Transcendence.Analytic
