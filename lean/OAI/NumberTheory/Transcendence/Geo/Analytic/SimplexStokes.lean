module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Smooth
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormFun
public import OAI.NumberTheory.Transcendence.Geo.Analytic.PlotCat
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stokes' formula on an ordered simplex

We parametrize the standard simplex by **descending** times, so that the
time coordinates (in order) are positively oriented for the given vertex
order, and use product Lebesgue measure. Fubini + FTC gives, for each coordinate,
two adjacent face terms. Assemble using multilinearity.

The result `Betti.orderedIntegral_d` is then used on plot spaces to get
`Analytic.Form.integrate` (integration on a smooth singular simplex) and
`Analytic.Form.integrate_d` (Stokes' formula there). We show this integral is
well-defined using *any* smooth extension, depends only on values of the form
on the image of the simplex, and commutes with pullback. See also
`Analytic.Form.integrate_one_dim` for the formula on paths.
-/

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace OAI.NumberTheory.Transcendence.Betti

variable {n : ℕ}

local notation "T" n:arg => Fin n → ℝ

lemma measurableSet_ordered (n : ℕ) : MeasurableSet (ordered n) :=
  (isClosed_ordered n).measurableSet

/-- Standard basis on time coordinates. -/
def timeVector (i : Fin n) : T n := Pi.single i 1

lemma timeVector_apply (i j : Fin n) :
    timeVector i j = if j = i then 1 else 0 := Pi.single_apply ..

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integrate over slices. -/
lemma integral_ordered_eq {f : T (n+1) → E}
    (hf : IntegrableOn f (ordered (n+1))) (i : Fin (n+1)) :
    ∫ t in ordered (n+1), f t =
      ∫ t in ordered n, ∫ y in Icc (lo t i) (hi t i), f (i.insertNth y t) := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove _ i).symm _
  rw [← integral_indicator (measurableSet_ordered _), ← he.integral_comp']
  have hi := (he.integrable_comp_emb e.measurableEmbedding).mpr
    ((integrable_indicator_iff (measurableSet_ordered _)).mpr hf)
  rw [Function.comp_def] at hi
  rw [integral_prod_symm _ hi, ← integral_indicator (measurableSet_ordered _)]
  refine integral_congr_ae (.of_forall fun t => ?_)
  classical
  change (∫ y, (ordered (n+1)).indicator f (i.insertNth y t)) = _
  by_cases ht : t ∈ ordered n
  · rw [indicator_of_mem ht, ← integral_indicator measurableSet_Icc]
    refine integral_congr_ae (.of_forall fun y => ?_)
    simp only [indicator, insertNth_mem_ordered, ht, true_and]
  · simp [indicator, insertNth_mem_ordered, ht]

lemma hasDerivAt_insert (i : Fin (n+1)) (t : T n) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ i.insertNth z t) (timeVector i) y := by
  have : (fun z : ℝ ↦ i.insertNth z t) =
      fun z ↦ (i.insertNth 0 t : T (n+1)) + z • timeVector i := by
    funext z k
    cases k using Fin.succAboveCases i <;> simp [timeVector_apply]
  rw [this]
  simpa using ((hasDerivAt_id' y).smul_const (timeVector i)).const_add
    (i.insertNth 0 t : T (n+1))

omit [NormedSpace ℝ E] in
lemma integrableOn_faceTM {f : T (n+1) → E} (hf : ContinuousOn f (ordered _))
    (j : Fin (n+2)) :
    IntegrableOn (fun t => f (faceTM j t)) (ordered n) :=
  (hf.comp (contDiff_faceTM (d := 0) j).continuous.continuousOn (fun _ => faceTM_mem j))
    |>.integrableOn_compact (isCompact_ordered n)

/-- The fundamental theorem of calculus along slices.
No condition on the function away from the simplex (except for C¹ at each point). -/
lemma integral_ordered_fderiv [CompleteSpace E] {f : T (n+1) → E}
    (hf : ∀ t ∈ ordered _, ContDiffAt ℝ 1 f t) (i : Fin (n+1)) :
    ∫ t in ordered _, fderiv ℝ f t (timeVector i) =
      (∫ t in ordered _, f (faceTM i.castSucc t)) - ∫ t in ordered _, f (faceTM i.succ t) := by
  have hfc : ContinuousOn f (ordered _) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  have hd : ContinuousOn (fun t => fderiv ℝ f t (timeVector i)) (ordered _) := fun t ht =>
    (((hf t ht).continuousAt_fderiv one_ne_zero).clm_apply
      continuousAt_const).continuousWithinAt
  rw [integral_ordered_eq (hd.integrableOn_compact (isCompact_ordered _)) i,
    ← integral_sub (integrableOn_faceTM hfc _) (integrableOn_faceTM hfc _)]
  refine setIntegral_congr_fun (measurableSet_ordered _) fun t ht => ?_
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (lo_le_hi ht i),
    faceTM_castSucc, faceTM_succ]
  have hmem : MapsTo (fun y : ℝ => i.insertNth y t) (uIcc (lo t i) (hi t i)) (ordered _) := by
    rw [uIcc_of_le (lo_le_hi ht i)]
    exact fun y hy => (insertNth_mem_ordered t _ _).mpr ⟨ht, hy⟩
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun y => f (i.insertNth y t)) (fun y hy => ?_) ?_
  · exact ((hf _ (hmem hy)).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt _
      (hasDerivAt_insert i t y)
  · exact (hd.comp (fun y _ =>
      (hasDerivAt_insert i t y).continuousAt.continuousWithinAt) hmem).intervalIntegrable

end

/-- Tangent vectors to an oriented face, in order. -/
def faceVectors (j : Fin (n+2)) (t : T n) (k : Fin n) : T (n+1) :=
  fderiv ℝ (faceTM j) t (timeVector k)

lemma faceVectors_of_insertNth (j : Fin (n+2)) (i : Fin (n+1)) (g : T n → ℝ)
    (h : ∀ s, faceTM j s = i.insertNth (g s) s) (t : T n) (k : Fin n) :
    faceVectors j t k = i.removeNth timeVector k +
      fderiv ℝ g t (timeVector k) • timeVector i := by
  funext l
  have hd := ((contDiff_faceTM (d := 1) j).differentiable one_ne_zero t)
  have e : faceVectors j t k l =
      fderiv ℝ (fun s => faceTM j s l) t (timeVector k) := by rw [fderiv_apply hd]; rfl
  rw [e, Pi.add_apply, Pi.smul_apply, Fin.removeNth_apply]
  cases l using Fin.succAboveCases i
  · simp [h, timeVector_apply]
  · rename_i l
    simp only [h, Fin.insertNth_apply_succAbove]
    rw [(hasFDerivAt_apply l t).fderiv]
    simp [timeVector_apply]

lemma faceVectors_zero (t : T n) :
    faceVectors 0 t = (0 : Fin (n+1)).removeNth timeVector := by
  funext k
  rw [faceVectors_of_insertNth _ 0 (fun _ => 1)
    (fun s => by simpa using faceTM_castSucc s 0)]
  simp

lemma faceVectors_last (t : T n) :
    faceVectors (Fin.last _) t = (Fin.last n).removeNth timeVector := by
  funext k
  rw [faceVectors_of_insertNth _ (Fin.last n) (fun _ => 0)
    (fun s => by simpa using faceTM_succ s (Fin.last n))]
  simp

lemma faceVectors_mid_hi (i : Fin n) (t : T n) (k : Fin n) :
    faceVectors i.succ.castSucc t k =
      i.succ.removeNth timeVector k + if k = i then timeVector i.succ else 0 := by
  rw [faceVectors_of_insertNth _ i.succ (fun t => t i)
    (fun s => by rw [faceTM_castSucc, hi_succ]), (hasFDerivAt_apply i t).fderiv]
  simp [timeVector_apply, eq_comm]

lemma faceVectors_mid_lo (i : Fin n) (t : T n) (k : Fin n) :
    faceVectors i.succ.castSucc t k =
      i.castSucc.removeNth timeVector k + if k = i then timeVector i.castSucc else 0 := by
  rw [faceVectors_of_insertNth _ i.castSucc (fun t => t i)
    (fun s => by simpa using faceTM_succ s i.castSucc), (hasFDerivAt_apply i t).fderiv]
  simp [timeVector_apply, eq_comm]

open Analytic

lemma eval_faceVectors_mid (i : Fin n) (t : T n) (a : Ext (T (n+1))) :
    Ext.eval (faceVectors i.succ.castSucc t) a =
      Ext.eval (i.succ.removeNth timeVector) a +
      Ext.eval (i.castSucc.removeNth timeVector) a := by
  let v := faceVectors i.succ.castSucc t
  let u := i.succ.removeNth timeVector
  let w := i.castSucc.removeNth timeVector
  have hv : v i = u i + w i := by
    simp only [v, u, w, faceVectors_mid_hi, ite_eq_left, Fin.removeNth_apply, Fin.succAbove_castSucc_self]
  have hu : Function.update v i (u i) = u := Function.update_eq_iff.mpr
    ⟨rfl, fun k hk => by simp only [v, faceVectors_mid_hi, ite_eq_right hk, add_zero]; rfl⟩
  have hw : Function.update v i (w i) = w := Function.update_eq_iff.mpr
    ⟨rfl, fun k hk => by simp only [v, faceVectors_mid_lo, ite_eq_right hk, add_zero]; rfl⟩
  simp only [← Ext.toAlt_apply]
  change Ext.toAlt n a v = _
  rw [← Function.update_eq_self i v, hv, AlternatingMap.map_update_add, hu, hw]

private lemma assemble_faces (a b : Fin (n+1) → ℂ) (f : Fin (n+2) → ℂ)
    (h₀ : f 0 = a 0) (h₁ : f (Fin.last _) = b (Fin.last _))
    (hm : ∀ i : Fin n, f i.succ.castSucc = a i.succ + b i.castSucc) :
    (∑ i, (-1 : ℂ)^i.val * (a i - b i)) = ∑ j, (-1 : ℂ)^j.val * f j := by
  have e (i : Fin (n+1)) : (-1 : ℂ)^i.val * (a i - b i) =
      (-1)^i.val * a i + (-1)^i.succ.val * b i := by
    rw [Fin.val_succ, pow_succ, mul_neg_one, neg_mul, ← sub_eq_add_neg, mul_sub]
  simp only [e]
  rw [Finset.sum_add_distrib, Fin.sum_univ_castSucc (fun i => (-1)^i.val * f i),
    Fin.sum_univ_castSucc (fun i => (-1)^i.succ.val * b i), Fin.sum_univ_succ]
  rw [Fin.sum_univ_succ, h₁]
  simp only [hm, mul_add, Finset.sum_add_distrib, Fin.castSucc_zero, h₀, add_assoc]
  rfl

/-- Integral of a differential form on the ordered simplex. -/
def orderedIntegral (a : T n → Ext (T n)) : ℂ :=
  ∫ t in ordered n, Ext.eval timeVector (a t)

lemma orderedIntegral_congr {a b : T n → Ext (T n)} (h : EqOn a b (ordered n)) :
    orderedIntegral a = orderedIntegral b :=
  setIntegral_congr_fun (measurableSet_ordered _) fun _ ht => congrArg _ (h ht)

lemma orderedIntegral_face (j : Fin (n+2)) (a : T (n+1) → Ext (T (n+1))) :
    orderedIntegral (Ext.pullback (faceTM j) a) =
      ∫ t in ordered n, Ext.eval (faceVectors j t) (a (faceTM j t)) := by
  rw [orderedIntegral]
  simp only [Ext.pullback, Ext.eval_pull]
  rfl

/-- Stokes' formula on the ordered simplex. -/
theorem orderedIntegral_d {a : T (n+1) → Ext (T (n+1))}
    (ha : ∀ t ∈ ordered _, ContDiffAt ℝ 1 a t) :
    orderedIntegral (Ext.d a) =
      ∑ j : Fin (n+2), (-1 : ℂ)^j.val * orderedIntegral (Ext.pullback (faceTM j) a) := by
  let f (i : Fin (n+1)) (t : T (n+1)) := Ext.eval (i.removeNth timeVector) (a t)
  have hf (i) (t) (ht : t ∈ ordered _) : ContDiffAt ℝ 1 (f i) t :=
    Ext.contDiffAt_eval (fun _ => contDiffAt_const) (ha _ ht)
  have hfI (i) := integrableOn_faceTM (f := f i) (fun t ht =>
    (hf i t ht).continuousAt.continuousWithinAt)
  have hd (i) : IntegrableOn
      (fun t => (-1 : ℂ)^i.val * fderiv ℝ (f i) t (timeVector i)) (ordered _) :=
    ContinuousOn.integrableOn_compact (isCompact_ordered _) fun t ht =>
      (continuousAt_const.mul (((hf i t ht).continuousAt_fderiv one_ne_zero).clm_apply
        continuousAt_const)).continuousWithinAt
  have e : orderedIntegral (Ext.d a) =
      ∫ t in ordered _, ∑ i, (-1 : ℂ)^i.val * fderiv ℝ (f i) t (timeVector i) :=
    setIntegral_congr_fun (measurableSet_ordered _) fun t ht =>
      Ext.eval_d ((ha t ht).differentiableAt one_ne_zero) _
  rw [e, integral_finsetSum _ (fun i _ => hd i)]
  simp only [integral_const_mul, integral_ordered_fderiv (hf _), orderedIntegral_face]
  refine assemble_faces _ _ _ ?_ ?_ ?_
  · simp only [faceVectors_zero]; rfl
  · simp only [faceVectors_last]; rfl
  · intro i
    rw [← integral_add (hfI _ _) (hfI _ _)]
    exact setIntegral_congr_fun (measurableSet_ordered _) fun t _ =>
      eval_faceVectors_mid i t _

lemma ordered_zero : ordered 0 = univ := by
  ext
  exact iff_of_true ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩ trivial

lemma integral_ordered_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (f : T 0 → E) :
    ∫ t in ordered 0, f t = f 0 := by
  have h : volume (univ : Set (T 0)) = 1 := by
    change Measure.pi _ _ = _
    rw [Measure.pi_univ]; simp
  rw [ordered_zero, setIntegral_univ, integral_unique, measureReal_def, h,
    ENNReal.toReal_one, one_smul]
  exact congrArg f (Subsingleton.elim _ _)

lemma orderedIntegral_zero_dim (a : T 0 → Ext (T 0)) :
    orderedIntegral a = Ext.aug (a 0) := by
  rw [orderedIntegral, integral_ordered_zero, Ext.eval_zero]

lemma integral_ordered_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : T 1 → E} (hf : IntegrableOn f (ordered 1)) :
    ∫ t in ordered 1, f t = ∫ x : ℝ in 0..1, f (fun _ => x) := by
  rw [integral_ordered_eq (n := 0) hf 0, integral_ordered_zero,
    hi_zero, show lo (0 : T 0) 0 = 0 from lo_last _, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]
  refine setIntegral_congr_fun measurableSet_Ioc fun x _ => congrArg f (funext fun i => ?_)
  rw [show i = 0 by omega, Fin.insertNth_apply_same]

lemma volume_real_ordered (n : ℕ) :
    volume.real (ordered n) = (n.factorial : ℝ)⁻¹ := by
  induction n with
  | zero =>
    simpa only [setIntegral_const, smul_eq_mul, mul_one, Nat.factorial_zero, Nat.cast_one,
      inv_one] using integral_ordered_zero (fun _ => (1 : ℝ))
  | succ n ih =>
    have sl (i : Fin (n+1)) : volume.real (ordered (n+1)) = ∫ t in ordered n, bary t i := by
      have h := integral_ordered_eq
        (continuousOn_const (c := (1 : ℝ)) |>.integrableOn_compact (isCompact_ordered _)) i
      rw [setIntegral_const, smul_eq_mul, mul_one] at h
      rw [h]
      refine setIntegral_congr_fun (measurableSet_ordered _) fun t ht => ?_
      rw [setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (lo_le_hi ht i)]
      rfl
    have h := Finset.sum_congr (rfl : Finset.univ = _) (fun i _ => sl i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← integral_finsetSum] at h
    · simp only [sum_bary, setIntegral_const, smul_eq_mul, mul_one, ih] at h
      rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, ← h, inv_mul_cancel_left₀ (by positivity)]
    · intro i _
      exact (((continuous_apply i).comp
        (contDiff_bary (d := 0)).continuous).continuousOn).integrableOn_compact
          (isCompact_ordered _)

end OAI.NumberTheory.Transcendence.Betti

/-! ## Integration on smooth singular simplices -/

namespace OAI.NumberTheory.Transcendence.Analytic

open Betti CategoryTheory Simplicial

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y] {n : ℕ}

namespace Form

lemma continuousOn_ordered_eval (α : Form X) {F : (Fin n → ℝ) → X} (hf : SmoothOn F (ordered n)) :
    ContinuousOn (α.eval F) (ordered n) :=
  fun _ ht => (α.contDiffAt_eval (Tests.top (hf ht))).continuousAt.continuousWithinAt

lemma integrable_ordered_eval (α : Form X) {F : (Fin n → ℝ) → X} (hf : SmoothOn F (ordered n)) :
    IntegrableOn (fun t => Ext.eval timeVector (α.eval F t)) (ordered n) :=
  ((Ext.eval _).continuous_of_finiteDimensional.comp_continuousOn (α.continuousOn_ordered_eval hf))
    |>.integrableOn_compact (isCompact_ordered n)

/-- Integrate a global form on a smooth singular simplex. -/
def integrate (s : (smoothSing X) _⦋n⦌) : Form X →ₗ[ℂ] ℂ where
  toFun α := orderedIntegral (α.eval (smoothSing_smoothSimplex s).extension)
  map_add' α β := by
    have h := (smoothSing_smoothSimplex s).smoothOn_extension
    simp only [orderedIntegral, eval_add, map_add]
    exact integral_add (α.integrable_ordered_eval h) (β.integrable_ordered_eval h)
  map_smul' r α := by
    simp only [orderedIntegral, eval_smul, map_smul, RingHom.id_apply, integral_smul]

lemma eval_congr_ordered (α : Form X) {F G : (Fin n → ℝ) → X}
    (hf : SmoothOn F (ordered n)) (hg : SmoothOn G (ordered n))
    (e : EqOn F G (ordered n)) : EqOn (α.eval F) (α.eval G) (ordered n) := by
  refine EqOn.of_subset_closure ?_ (α.continuousOn_ordered_eval hf)
    (α.continuousOn_ordered_eval hg) interior_subset (closure_interior_ordered n).ge
  intro t ht
  exact α.eval_congr ((Filter.eventually_mem_set.mpr (mem_interior_iff_mem_nhds.mp ht)).mono
    (fun _ hu => e hu))

lemma integrate_def (s : (smoothSing X) _⦋n⦌) (α : Form X) :
    integrate s α = orderedIntegral (α.eval (smoothSing_smoothSimplex s).extension) := rfl

/-- Formula using any smooth extension. -/
lemma integrate_eq (s : (smoothSing X) _⦋n⦌) (α : Form X)
    {F : (Fin n → ℝ) → X} (hf : SmoothOn F (ordered n))
    (e : ∀ x, F (times x) = s.val x) :
    integrate s α = ∫ t in ordered n, Ext.eval timeVector (α.eval F t) := by
  refine orderedIntegral_congr (α.eval_congr_ordered
    (smoothSing_smoothSimplex s).smoothOn_extension hf ?_)
  rw [← range_times]
  rintro _ ⟨x, rfl⟩
  rw [SmoothSimplex.extension_times, e]

lemma integrate_congr (s : (smoothSing X) _⦋n⦌) {α β : Form X}
    (h : ∀ x, α.EqAt β (s.val x)) :
    integrate s α = integrate s β := by
  rw [integrate_def, integrate_def]
  apply orderedIntegral_congr
  rw [← range_times]
  rintro _ ⟨x, rfl⟩
  exact EqAt.eval (by rw [SmoothSimplex.extension_times]; exact h x)

lemma integrate_zero_of (s : (smoothSing X) _⦋n⦌) {α : Form X}
    (h : ∀ x, α.ZeroAt (s.val x)) : integrate s α = 0 := by
  rw [integrate_congr s h, map_zero]

lemma integrate_zero_dim (s : (smoothSing X) _⦋0⦌) (α : Form X) :
    integrate s α = α.value (s.val (vertex 0)) := by
  rw [integrate_def, orderedIntegral_zero_dim]
  rw [Subsingleton.elim (0 : Fin 0 → ℝ) (times (vertex 0)),
    aug_eval _ ((smoothSing_smoothSimplex s).smoothOn_extension (times_mem _)),
    SmoothSimplex.extension_times]

lemma integrate_proj (s : (smoothSing X) _⦋n⦌) (k : ℤ) (α : Form X) :
    integrate s (proj k α) = if k = n then integrate s α else 0 := by
  simp only [integrate_def, orderedIntegral, eval_proj, Ext.eval_proj]
  split
  · rfl
  · exact integral_zero _ _

lemma HasDeg.integrate_eq_zero (s : (smoothSing X) _⦋n⦌) {k : ℤ}
    {α : Form X} (h : α.HasDeg k) (hn : k ≠ n) :
    integrate s α = 0 := by
  rw [← h.proj_self, integrate_proj, ite_eq_right hn]

lemma integrate_pullGlobal {s : (smoothSing X) _⦋n⦌} {t : (smoothSing Y) _⦋n⦌}
    (f : X → Y) (hf : ∀ x, SmoothAt f x) (e : ∀ x, f (s.val x) = t.val x) (α : Form Y) :
    integrate s (pullGlobal f hf α) = integrate t α := by
  have h := smoothSing_smoothSimplex s
  have hg : SmoothOn (f ∘ h.extension) (ordered _) :=
    fun x hx => (hf _).comp (h.smoothOn_extension hx)
  rw [integrate_def, integrate_eq t α hg (by simp [e])]
  exact orderedIntegral_congr (fun _ hx => eval_pullGlobal (h.smoothOn_extension hx))

lemma integrate_smoothMap (s : (smoothSing X) _⦋n⦌) (f : C(X,Y)) (hf : ∀ x, SmoothAt f x)
    (α : Form Y) :
    integrate ((smoothMap f hf).app.app _ s) α = integrate s (pullGlobal f hf α) :=
  (integrate_pullGlobal f hf (fun _ => rfl) α).symm

lemma integrate_bar (s : (smoothSing X) _⦋n⦌) (α : Form X) :
    integrate s (bar α) = (starRingEnd ℂ) (integrate s α) := by
  simp only [integrate_def, orderedIntegral, eval_bar, Ext.eval_bar, integral_conj]
/-- Stokes' formula on smooth singular simplices. -/
theorem integrate_d (s : (smoothSing X) _⦋n+1⦌) (α : Form X) :
    integrate s (d α) = ∑ j : Fin (n+2), (-1 : ℂ)^j.val * integrate ((smoothSing X).δ j s) α := by
  have h := smoothSing_smoothSimplex s
  have hv (t) (ht : t ∈ ordered _) := Tests.top (h.smoothOn_extension ht)
  rw [integrate_def, orderedIntegral_congr (fun t ht => eval_d α (hv t ht)),
    orderedIntegral_d (fun t ht => (α.contDiffAt_eval (hv t ht)).of_le (by simp))]
  refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
  have hj (t) : SmoothAt (faceTM j) t := smoothAt_of_contDiff (contDiff_faceTM j)
  have hg : SmoothOn (h.extension ∘ faceTM j) (ordered _) :=
    fun t ht => (h.smoothOn_extension (faceTM_mem j ht)).comp (hj t)
  have e (x) : (h.extension ∘ faceTM j) (times x) = ((smoothSing X).δ j s).val x := by
    rw [Function.comp_apply, ← times_face, SmoothSimplex.extension_times]
    rfl
  rw [integrate_eq _ α hg e]
  exact orderedIntegral_congr (fun t ht => (α.eval_comp (hv _ (faceTM_mem j ht)) (hj t)).symm)

/-! ## Paths -/

lemma integrate_one_dim (s : (smoothSing X) _⦋1⦌) (α : Form X) {F : ℝ → X}
    (hf : SmoothOn F (Icc 0 1)) (e : ∀ x, F (times x 0) = s.val x) :
    integrate s α = ∫ u in 0..1, Ext.eval (fun _ : Fin 1 => (1 : ℝ)) (α.eval F u) := by
  let p : (Fin 1 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  have hg : SmoothOn (F ∘ p) (ordered _) :=
    fun t ht => (show SmoothAt F (p t) from hf (ht.2 0)).comp (smoothAt_clm _)
  rw [integrate_eq _ α hg e, integral_ordered_one (α.integrable_ordered_eval hg)]
  refine intervalIntegral.integral_congr fun u hu => ?_
  rw [uIcc_of_le zero_le_one] at hu
  have hp : Tests ⊤ F (p (fun _ => u)) := Tests.top (hf hu)
  rw [α.eval_comp hp (smoothAt_clm _), p.fderiv, Ext.eval_pull]
  have : (fun i => p (timeVector i)) = fun _ => 1 := by
    funext i
    change timeVector i 0 = 1
    rw [Subsingleton.elim i 0, timeVector_apply, ite_eq_left rfl]
  rw [this]
  rfl

end Form

/-- Smooth simplex test functor. -/
@[implicit_reducible]
def PlotCat.smoothTest (k : Reg) : PlotCat.{0} k ⥤ Test where
  obj X := Betti.smoothTest X
  map f := smoothMap f.toContinuousMap (fun x => (f.regAt x).smoothAt)
  map_id _ := smoothMap_id
  map_comp _ _ := Test.Hom.ext rfl

theorem PlotCat.smoothTest_forget (k : Reg) :
    PlotCat.smoothTest k ⋙ Test.forget = PlotCat.forgetTop k := rfl

end OAI.NumberTheory.Transcendence.Analytic
