module

public import OAI.NumberTheory.Transcendence.Curves.PeriodSpec
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Comparison with nested integrals

Smooth path representatives, and the identification with nested ordinary integrals
along piecewise-C¹ paths.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

open Analytic Set Filter Topology


variable {X : Type*} [TopologicalSpace X] {x y z : X}

open Path.Homotopic in
/-- Induction by paths in a neighborhood of each point. -/
@[elab_as_elim] theorem path_class_induction {P : ∀ {x y : X}, πpath x y → Prop}
    (small : ∀ x : X, ∃ U ∈ 𝓝 x, ∀ ⦃y z : X⦄ (p : Path y z),
      (∀ t, p t ∈ U) → P (.mk p))
    (trans : ∀ ⦃x y z⦄ (γ : πpath x y) (δ : πpath y z), P γ → P δ → P (γ.trans δ))
    (γ : πpath x y) : P γ := by
  have eq : P γ = P (.refl x) := by
    refine PathFn.constant (F := fun _ δ => P δ) fun z δ => ?_
    obtain ⟨U, hU, h⟩ := small z
    refine ⟨U, hU, fun _ p hp => propext ⟨?_, fun t => trans _ _ t (h p hp)⟩⟩
    intro t
    simpa using trans _ _ t (h p.symm (fun _ => hp _))
  rw [eq]
  obtain ⟨_, hU, h⟩ := small x
  exact h (Path.refl x) (fun _ => mem_of_mem_nhds hU)

variable [Plots X]

/-- Smooth with sitting instants. -/
structure Sits (p : Path x y) : Prop where
  smooth (t) : SmoothAt p.extend t
  source : ∀ᶠ t in 𝓝 (0:ℝ), p.extend t = x
  target : ∀ᶠ t in 𝓝 (1:ℝ), p.extend t = y

lemma Sits.trans {p : Path x y} {q : Path y z} (hp : Sits p) (hq : Sits q) :
    Sits (p.trans q) := by
  have d₁ (t : ℝ) : SmoothAt (fun s => 2*s) t :=
    smoothAt_of_contDiff (by fun_prop)
  have d₂ (t : ℝ) : SmoothAt (fun s => 2*s-1) t :=
    smoothAt_of_contDiff (by fun_prop)
  have left {t : ℝ} (ht : t < 1/2) :
      (p.trans q).extend =ᶠ[𝓝 t] (p.extend ∘ fun s => 2*s) :=
    (gt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_le_half q hs.le
  have right {t : ℝ} (ht : 1/2 < t) :
      (p.trans q).extend =ᶠ[𝓝 t] (q.extend ∘ fun s => 2*s-1) :=
    (lt_mem_nhds ht).mono fun _ hs => p.extend_trans_of_half_le q hs.le
  constructor
  · intro t
    rcases lt_trichotomy t (1/2) with ht|rfl|ht
    · exact ((hp.smooth _).comp (d₁ t)).congr (left ht).symm
    · refine (regAt_const (c := y)).congr ?_
      filter_upwards [
        (d₁ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hp.target),
        (d₂ (1/2)).continuousAt.tendsto.eventually (by norm_num; exact hq.source)]
        with s h₁ h₂
      rcases le_total s (1/2) with h|h
      · rw [p.extend_trans_of_le_half q h, h₁]
      · rw [p.extend_trans_of_half_le q h, h₂]
    · exact ((hq.smooth _).comp (d₂ t)).congr (right ht).symm
  · exact (left (by norm_num)).trans
      ((d₁ 0).continuousAt.tendsto.eventually (show ∀ᶠ t in _, p.extend t = x by simpa using hp.source))
  · exact (right (by norm_num)).trans
      ((d₂ 1).continuousAt.tendsto.eventually (show ∀ᶠ t in _, q.extend t = z by norm_num; exact hq.target))

open scoped unitInterval

omit [Plots X] in
lemma path_mk_eq_of_convex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : OpenPartialHomeomorph X E) {s : Set E} (hs : Convex ℝ s) (h : s ⊆ e.target)
    (p q : Path x y) (hp : ∀ t, p t ∈ e.source ∧ e (p t) ∈ s)
    (hq : ∀ t, q t ∈ e.source ∧ e (q t) ∈ s) :
    Path.Homotopic.Quotient.mk p = .mk q := by
  refine Path.Homotopic.Quotient.eq.mpr ⟨{
    toFun := fun z => e.symm (AffineMap.lineMap (e (p z.2)) (e (q z.2)) (z.1 : ℝ))
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_
    prop' := ?_ }⟩
  · refine e.symm.continuousOn.comp_continuous ?_ (fun z =>
      h (hs.lineMap_mem (hp z.2).2 (hq z.2).2 z.1.2))
    have cp : Continuous (fun z : I × I => e (p z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hp z.2).1)
    have : Continuous (fun z : I × I => e (q z.2)) :=
      e.continuousOn.comp_continuous (by fun_prop) (fun z => (hq z.2).1)
    simp only [AffineMap.lineMap_apply_module']
    exact ((continuous_subtype_val.comp continuous_fst).smul (this.sub cp)).add cp
  · intro t; simp [e.left_inv (hp t).1]
  · intro t; simp [e.left_inv (hq t).1]
  · intro t u hu
    have : q u = p u := by rcases hu with rfl | rfl <;> simp
    simp [this, e.left_inv (hp u).1]

open Real

theorem exists_sits_path [CManifold X] (γ : πpath x y) :
    ∃ p : Path x y, Path.Homotopic.Quotient.mk p = γ ∧ Sits p := by
  refine path_class_induction ?_ ?_ γ
  · intro x
    obtain ⟨n, e, hx⟩ := CManifold.exists_dim x
    obtain ⟨r, hr, h⟩ := Metric.isOpen_iff.mp e.open_target (e x) (e.map_source hx)
    refine ⟨_, inter_mem (e.open_source.mem_nhds hx)
      ((e.continuousAt hx) (Metric.ball_mem_nhds (e x) hr)), ?_⟩
    intro y z p hp
    have hp' : ∀ t, p t ∈ e.source ∧ e (p t) ∈ Metric.ball (e x) r := hp
    have hy := hp' 0; rw [p.source] at hy
    have hz := hp' 1; rw [p.target] at hz
    let g (t : ℝ) := AffineMap.lineMap (e y) (e z) (smoothTransition (3*t-1))
    have hg (t) : g t ∈ Metric.ball (e x) r :=
      (convex_ball ..).lineMap_mem hy.2 hz.2 ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    let f := e.symm ∘ g
    have df (t) : SmoothAt f t := by
      refine (e.symm.smoothAt (h (hg t))).comp (smoothAt_of_contDiff ?_)
      simp only [g, AffineMap.lineMap_apply_module']
      fun_prop
    have cont : Continuous f := continuous_iff_continuousAt.mpr fun t => (df t).continuousAt
    have left (t : ℝ) (ht : t < 1/3) : f t = y := by
      simp [f, g, smoothTransition.zero_of_nonpos (show 3*t-1 ≤ 0 by linarith), e.left_inv hy.1]
    have right (t : ℝ) (ht : 2/3 < t) : f t = z := by
      simp [f, g, smoothTransition.one_of_one_le (show 1 ≤ 3*t-1 by linarith), e.left_inv hz.1]
    let q : Path y z := ⟨⟨_, cont.comp continuous_subtype_val⟩,
      left 0 (by norm_num), right 1 (by norm_num)⟩
    have eq (t : ℝ) : q.extend t = f t := by
      rcases lt_or_ge t 0 with ht | ht
      · rw [q.extend_of_le_zero ht.le, left t (by linarith)]
      rcases lt_or_ge 1 t with ht' | ht'
      · rw [q.extend_of_one_le ht'.le, right t (by linarith)]
      rw [q.extend_apply ⟨ht, ht'⟩]
      rfl
    refine ⟨q, (path_mk_eq_of_convex e.toOpenPartialHomeomorph (convex_ball ..) h p q hp' ?_).symm,
      ⟨fun t => (df t).congr (.of_forall fun u => (eq u).symm), ?_, ?_⟩⟩
    · intro t
      refine ⟨e.map_target (h (hg t)), ?_⟩
      change e (e.symm (g t)) ∈ _
      rw [e.right_inv (h (hg t))]
      exact hg t
    · exact (gt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (left t ht)
    · exact (lt_mem_nhds (by norm_num)).mono fun t ht => (eq t).trans (right t ht)
  · rintro _ _ _ _ _ ⟨p, rfl, hp⟩ ⟨q, rfl, hq⟩
    exact ⟨p.trans q, rfl, hp.trans hq⟩


/-! ### Differentiating branches along a real parameter -/

variable {T : Type*} [TopologicalSpace T]

omit [Plots X] in
lemma BranchAt.continuousAt {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) : ContinuousAt c t := by
  intro U hU
  change ∀ᶠ s in 𝓝 t, c s ∈ U
  filter_upwards [h U hU] with s hs
  obtain ⟨p, hp, -⟩ := hs
  simpa using hp 1

lemma HasPathDerivAt.branch_continuous [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω)
    (h : BranchAt c γ t) :
    ContinuousAt (fun s => F (γ s)) t := by
  obtain ⟨e, he⟩ := IsAnalyticCurve.charts (c t)
  obtain ⟨g, hg, d⟩ := d
  have := (d (e.left_inv he) (e.symm_regAt (e.map_source he))).continuousAt.comp
    (f := e ∘ c) ((e.continuousAt he).comp h.continuousAt)
  refine this.congr ?_
  filter_upwards [h.continuousAt.tendsto.eventually (e.eventually_left_inv he), hg.branch h]
    with s e₁ e₂
  exact (congrArg g e₁).trans e₂.symm

lemma iteratedIntegral_continuousAt [IsAnalyticCurve X]
    {c : T → X} {γ : ∀ t, πpath x (c t)} {t}
    (h : BranchAt c γ t) (l) :
    ContinuousAt (fun s => iteratedIntegral (γ s) l) t :=
  (iteratedIntegral_deriv _ l).branch_continuous h

lemma HasPathDerivAt.branch_real
    {c : ℝ → X} {γ : ∀ t, πpath x (c t)} {t}
    {F : PathFn x ℂ} {ω : (ℂ → X) → ℂ → ℂ}
    (d : HasPathDerivAt F (γ t) ω) (h : BranchAt c γ t)
    {p : ℂ → X} {u : ℝ → ℂ} {v : ℂ}
    (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) :
    HasDerivAt (fun s => F (γ s)) (ω p (u t) * v) t := by
  obtain ⟨g, hg, d⟩ := d
  exact ((d eq.self_of_nhds.symm hp).comp t du).congr_of_eventuallyEq <|
    (show _ =ᶠ[𝓝 t] (g ∘ c) from hg.branch h).trans (eq.fun_comp _)

private lemma subdivision_mem {n : ℕ} {t : ℕ → ℝ}
    (ht₀ : t 0 = 0) (ht₁ : t n = 1) (h : ∀ i, i < n → t i < t (i+1)) :
    ∀ i, i ≤ n → t i ∈ Icc 0 1 := by
  have : MonotoneOn t (Iic n) :=
    monotoneOn_of_le_succ ordConnected_Iic (fun i _ _ hi => (h i hi).le)
  intro i hi
  rw [← ht₀, ← ht₁]
  exact ⟨this (Nat.zero_le _) hi (Nat.zero_le _), this hi self_mem_Iic hi⟩

/-- Abstract identification with nested integrals from piecewise ODEs. -/
lemma eq_wordIntegral {α : Type*} (w : α → ℝ → ℂ)
    (F : List α → ℝ → ℂ) (hF : ∀ l, ContinuousOn (F l) (Icc 0 1))
    (hn : ∀ t ∈ Icc (0:ℝ) 1, F [] t = 1) (h0 : ∀ a l, F (a :: l) 0 = 0)
    {n : ℕ} (t : ℕ → ℝ) (ht₀ : t 0 = 0) (ht₁ : t n = 1)
    (piece : ∀ i, i < n → t i < t (i+1) ∧ ∀ a,
      IntervalIntegrable (w a) MeasureTheory.volume (t i) (t (i+1)) ∧
      ∀ l, ∀ s ∈ Ioo (t i) (t (i+1)), HasDerivAt (F (a :: l)) (w a s * F l s) s)
    (l : List α) :
    EqOn (F l) (wordIntegral w l) (Icc 0 1) := by
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  induction l with
  | nil => simpa only [EqOn, wordIntegral] using hn
  | cons a l ih =>
    let f := fun s => w a s * F l s
    have aux (i) (hi : i ≤ n) : ∀ s ∈ Icc (0:ℝ) (t i),
        IntervalIntegrable f MeasureTheory.volume 0 s ∧
        F (a :: l) s = ∫ u in (0:ℝ)..s, f u := by
      induction i with
      | zero => simp [ht₀, h0]
      | succ i IH =>
        intro s hs
        rcases le_total s (t i) with h | h
        · exact IH (by omega) s ⟨hs.1, h⟩
        have hi' := (mem i (by omega)).1
        have sub := Icc_subset_Icc hi' (hs.2.trans (mem _ hi).2)
        obtain ⟨pre, eq⟩ := IH (by omega) _ ⟨hi', le_rfl⟩
        obtain ⟨integ, der⟩ := (piece i hi).2 a
        have int : IntervalIntegrable f MeasureTheory.volume (t i) s := by
          refine (integ.mono_set ?_).mul_continuousOn ?_
          · rw [uIcc_of_le h, uIcc_of_le (h.trans hs.2)]
            exact Icc_subset_Icc le_rfl hs.2
          · rw [uIcc_of_le h]
            exact (hF l).mono sub
        refine ⟨pre.trans int, ?_⟩
        rw [← intervalIntegral.integral_add_adjacent_intervals pre int, ← eq,
          intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h
            ((hF (a::l)).mono sub)
            (fun x hx => der l x ⟨hx.1, hx.2.trans_le hs.2⟩) int]
        abel
    intro s hs
    rw [(aux n le_rfl s (by rwa [ht₁])).2, wordIntegral]
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs.1]
    exact fun _ ht => congrArg (_ * ·) (ih ⟨ht.1, ht.2.trans hs.2⟩)

omit [Plots X] in
/-- Clipped initial segment of a path as path class on the whole real line. -/
@[expose] def segmentTo (p : Path x y) (t : ℝ) : πpath (p 0) (p.extend t) :=
  .mk (p.subpath 0 (projIcc (0:ℝ) 1 zero_le_one t))

omit [Plots X] in
lemma branchAt_segmentTo (p : Path x y) (t : ℝ) :
    BranchAt p.extend (segmentTo p) t :=
  (branchAt_subpath p 0 _).comp continuous_projIcc.continuousAt

lemma iteratedIntegral_cast_fun (γ : πpath x y) {x' y' : X} (hx : x' = x) (hy : y' = y) :
    iteratedIntegral (γ.cast hx hy) = iteratedIntegral γ := by
  subst_vars; simp

lemma iteratedIntegral_segmentTo (p : Path x y) (t : I) :
    iteratedIntegral (segmentTo p t) = iteratedIntegral (.mk (p.subpath 0 t)) := by
  change iteratedIntegral (.mk (p.subpath 0 (projIcc _ _ _ t))) = _
  rw [projIcc_of_mem _ t.2]

@[simp] lemma iteratedIntegral_segmentTo_zero (p : Path x y) :
    iteratedIntegral (segmentTo p 0) = iteratedIntegral (.refl x) := by
  rw [show (0:ℝ) = (0:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_self]
  exact congrArg (fun x => iteratedIntegral (.refl x)) p.source

@[simp] lemma iteratedIntegral_segmentTo_one (p : Path x y) :
    iteratedIntegral (segmentTo p 1) = iteratedIntegral (.mk p) := by
  rw [show (1:ℝ) = (1:I) from rfl, iteratedIntegral_segmentTo, Path.subpath_zero_one]
  exact iteratedIntegral_cast_fun (.mk p) p.source p.target

/-! ### Specialization to regular forms -/

/-- The geometric input: charts given by regular functions. -/
class CurveCoord : Prop where
  coordinate {k A : Type} [Field k] [CommRing A] [Algebra k A]
      [SmoothCurve k A] {ι : k →+* ℂ} (x : Sol ι A) :
    ∃ e : Chart (Sol ι A) ℂ, x ∈ e.source ∧ ∃ a : A, ∀ y ∈ e.source, e y = y a

open KaehlerDifferential

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
  {ι : k →+* ℂ} {x y : Sol ι A}

lemma PiecewiseSmooth.of_smoothAt {c : ℝ → Sol ι A} (h : ∀ t, SmoothAt c t) :
    PiecewiseSmooth c := by
  refine ⟨fun t _ => (h t).continuousAt.continuousWithinAt,
    1, fun n => n, by simp, by simp, fun i _ => ⟨by simp, fun a t _ => ?_⟩⟩
  exact (((Sol.regAt_apply _ a).comp (h t)).contDiffAt.of_le (by simp)).contDiffWithinAt

lemma pullCoeff_integrable {c : ℝ → Sol ι A} {s t : ℝ} (hst : s < t)
    (h : ∀ a : A, ContDiffOn ℝ 1 (fun r => c r a) (Icc s t))
    (l : List (A × A)) :
    IntervalIntegrable (pullCoeff c l) MeasureTheory.volume s t := by
  induction l with
  | nil => exact intervalIntegrable_const
  | cons p l ih =>
    have d := (h p.2).continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl
    have cont := (h p.1).continuousOn.mul d
    rw [← uIcc_of_le hst.le] at cont
    apply (cont.intervalIntegrable.add ih).congr_uIoo
    rw [uIoo_of_le hst.le, uIcc_of_le hst.le]
    intro r hr
    simp only [Pi.mul_apply, pullCoeff, List.map_cons, List.sum_cons]
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hr.1 hr.2)]

lemma pullCoeff_eval {c : ℝ → Sol ι A} {p : ℂ → Sol ι A} {t : ℝ}
    {u : ℝ → ℂ} {v : ℂ} (hp : HolAt p (u t)) (du : HasDerivAt u v t)
    (eq : c =ᶠ[𝓝 t] p ∘ u) (l : List (A × A)) :
    pullCoeff c l t = (oneForm ι (omegaExpr k l)).eval p (u t) * v := by
  induction l with
  | nil => simp [pullCoeff, omegaExpr]
  | cons a l ih =>
    have hd : HasDerivAt (fun s => c s a.2) _ t :=
      (((analytic_eval hp a.2).differentiableAt.hasDerivAt).comp t du).congr_of_eventuallyEq
        (eq.fun_comp (fun r => r a.2))
    have he : c t = p (u t) := eq.self_of_nhds
    simp only [pullCoeff, omegaExpr, List.map_cons, List.sum_cons] at ih ⊢
    rw [hd.deriv, ih, he, map_add, OneForm.add_eval, add_mul, oneForm_eval_smul,
      oneForm_eval_D _ hp, mul_assoc]

lemma CurveCoord.curve [CurveCoord] [SmoothCurve k A] :
    IsAnalyticCurve (Sol ι A) :=
  ⟨fun x => by obtain ⟨e, hx, -⟩ := CurveCoord.coordinate x; exact ⟨e, hx⟩⟩

lemma regularWord_branch [CurveCoord] [SmoothCurve k A]
    {c c' : ℝ → Sol ι A} {γ : ∀ t, πpath x (c t)} {t : ℝ}
    (h : BranchAt c γ t)
    (eq : c =ᶠ[𝓝 t] c') (d : ∀ a, DifferentiableAt ℝ (fun s => c' s a) t)
    (w : List (A × A)) (l : List Ω[A⁄k]) :
    HasDerivAt (fun s => regularWord (γ s) (omegaExpr k w :: l))
      (pullCoeff c' w t * regularWord (γ t) l) t := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨e, he, a, ha⟩ := CurveCoord.coordinate (c t)
  have du : DifferentiableAt ℝ (e ∘ c) t := by
    apply (d a).congr_of_eventuallyEq
    filter_upwards [h.continuousAt (e.open_source.mem_nhds he), eq] with s hs eq
    exact (ha _ hs).trans (eq ▸ rfl)
  have hp := e.symm_regAt (e.map_source he)
  have hp' : c =ᶠ[𝓝 t] e.symm ∘ (e ∘ c) :=
    (h.continuousAt.tendsto.eventually (e.eventually_left_inv he)).mono fun _ h => h.symm
  rw [pullCoeff_eval hp du.hasDerivAt (eq.symm.trans hp'), mul_right_comm]
  exact (iteratedIntegral_deriv_cons (γ t) _ _).branch_real h hp du.hasDerivAt hp'

lemma regularWord_eq [CurveCoord] [SmoothCurve k A]
    (p : Path x y) {c : ℝ → Sol ι A} (hc : PiecewiseSmooth c)
    (h : ∀ t : I, p t = c t) (l : List (List (A × A))) :
    EqOn (fun s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
      (wordIntegral (pullCoeff c) l) (Icc 0 1) := by
  have : IsAnalyticCurve (Sol ι A) := CurveCoord.curve
  obtain ⟨n, t, ht₀, ht₁, piece⟩ := hc.2
  have mem := subdivision_mem ht₀ ht₁ (fun i hi => (piece i hi).1)
  refine eq_wordIntegral _ (fun l s => regularWord (segmentTo p s) (l.map (omegaExpr k)))
    ?_ (fun _ _ => regularWord.nil _) ?_ t ht₀ ht₁ ?_ l
  · exact fun _ s _ => (iteratedIntegral_continuousAt (branchAt_segmentTo p s) _).continuousWithinAt
  · intros; simp [regularWord]
  · intro i hi
    obtain ⟨lt, d⟩ := piece i hi
    refine ⟨lt, fun a => ⟨pullCoeff_integrable lt d a, fun l s hs => ?_⟩⟩
    refine regularWord_branch (branchAt_segmentTo p s) ?_ ?_ a _
    · filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
      have : u ∈ I := ⟨(mem i hi.le).1.trans hu.1, hu.2.trans (mem _ hi).2⟩
      exact (p.extend_apply this).trans (h _)
    · exact fun f => ((d f).contDiffAt (Icc_mem_nhds hs.1 hs.2)).differentiableAt (by simp)

theorem IteratedComparison.assemblyStep [CurveCoord] : IteratedComparison where
  word p _ hc h l := by
    simpa only [regularWord, iteratedIntegral_segmentTo_one] using
      regularWord_eq p hc h l (right_mem_Icc.mpr zero_le_one)
  smooth {k A} _ _ _ _ {ι} _ _ γ := by
    have : CManifold (Sol ι A) := (isAnalyticCurve_iff.mp CurveCoord.curve).cManifold
    obtain ⟨p, hp, h⟩ := exists_sits_path γ
    exact ⟨p, hp, h.smooth, PiecewiseSmooth.of_smoothAt h.smooth⟩

end OAI.NumberTheory.Transcendence.Curves
