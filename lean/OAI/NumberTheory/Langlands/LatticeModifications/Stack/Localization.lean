module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stack.Wide

/-!
# Local choice of speeds and prediction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Stack

open Anchor Filter _root_.Topology
open scoped Ac

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {U : UFrame I}
variable {a : S.QuakeShape} {C : Set S.clock.Color} {r : ℝ} {D : Daylight S}
variable {n : Bower l a} {m : Mode n} {Ω : Plaque S}
variable {b : Banner l a} {e : Episode I l a}
variable {t j c J η w : ℝ}

lemma rhs_estimate (P : ℝ) :
    rhs b e Ω t j c η P = estimate Ω e.sigma t j c η b.w (S.clock.span e.polar) P := rfl

lemma forecast_cont {X : Type} [TopologicalSpace X]
    {v : X → Speeds S} {h : X → Polar S} {j : X → ℝ}
    (pos : ∀ x i, 0 < v x i) (cv : Continuous v) (ch : Continuous h) (cj : Continuous j) :
    Continuous (fun x => forecast (v x) (h x) (j x)) := by
  have sp : Continuous (fun x => S.clock.signed (h x)) :=
    (S.clock.signed (R := ℝ)).continuous_of_finiteDimensional.comp ch
  unfold forecast ClockData.contact ClockData.contactRed ClockData.ctCoeff
  refine (cj.pow _).mul (continuous_finsetSum _ fun a _ =>
    (cj.pow _).mul (continuous_const.mul (continuous_finsetProd _ fun i _ => ?_)))
  exact (((((continuous_apply i).comp cv).inv₀ (fun x => (pos x i).ne')).pow _).mul
    ((((continuous_apply i).comp sp).pow _).div_const _)).mul continuous_const

lemma forecast_integrable {v : Speeds S} (pos : ∀ i, 0 < v i) (h : Polar S) (a b : ℝ) :
    IntervalIntegrable (forecast v h) MeasureTheory.volume a b :=
  (forecast_cont (fun _ => pos) continuous_const continuous_const continuous_id).intervalIntegrable ..

private lemma estimate_cont {x : Speeds S × Hue S} (pos : ∀ i, 0 < x.1 i) :
    ContinuousAt (fun x => estimate Ω x.2.2 t j c 0 x.1 x.2.1 0) x := by
  let s := {x : Speeds S × Hue S | ∀ i, 0 < x.1 i}
  have hs : s ∈ 𝓝 x :=
    eventually_all.mpr fun i => ((continuous_apply i).comp continuous_fst).continuousAt.eventually
      (lt_mem_nhds (pos i))
  apply ContinuousOn.continuousAt _ hs
  rw [continuousOn_iff_continuous_domRestrict]
  unfold estimate
  have hsigma : Continuous (fun x : s => x.val.2.2 * area Ω) :=
    continuous_subtype_val.snd.snd.mul continuous_const
  refine ((hsigma.mul (forecast_cont (fun x : s => x.property)
    continuous_subtype_val.fst continuous_subtype_val.snd.fst continuous_const)).sub
      ((((hsigma.mul continuous_const).mul ?_).sub continuous_const).div_const _)).sub continuous_const
  apply intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
  exact forecast_cont (fun x : s × ℝ => x.1.property)
    (continuous_subtype_val.comp continuous_fst).fst
    (continuous_subtype_val.comp continuous_fst).snd.fst continuous_snd

private lemma estimate_affine (σ : ℝ) (v : Speeds S) (h : Polar S) (P : ℝ) :
    estimate Ω σ t j c η v h P = estimate Ω σ t j c 0 v h 0 + P/(c*t) - η := by
  unfold estimate; ring

private lemma localize {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : ℝ → X → Y → ℝ → ℝ) (pos : 0 < c*t) (hη : 0 < η)
    (aff : ∀ e x y p, f e x y p = f 0 x y 0 + p/(c*t) - e)
    {v h} (cont : ContinuousAt (fun z => f 0 z.1 z.2 0) (v,h)) :
    ∃ V ∈ 𝓝 v, ∃ H ∈ 𝓝 h, ∃ δ > 0,
      ∀ v₀ ∈ V, ∀ h₀ ∈ H, ∀ v' ∈ V, ∀ h' ∈ H,
        ∀ P P', P' ≤ P →
          f η v' h' (P' + δ) ≤ f (η/2) v₀ h₀ P := by
  let d := η/8
  have hd : 0 < d := by unfold d; positivity
  have ev := Metric.tendsto_nhds.mp cont d hd
  rw [nhds_prod_eq] at ev
  obtain ⟨V,hV,H,hH,near⟩ := mem_prod_iff.mp ev
  refine ⟨V,hV,H,hH,d*(c*t),mul_pos hd pos,?_⟩
  intro v₀ hv₀ h₀ hh₀ v' hv' h' hh' P P' hP
  have dist (x) (hx : x ∈ V) (y) (hy : y ∈ H) :=
    abs_lt.mp (show |f 0 x y 0 - f 0 v h 0| < d from
      by rw [← Real.dist_eq]; exact near (a := (x,y)) ⟨hx,hy⟩)
  rw [aff η, aff (η/2), add_div, mul_div_cancel_right₀ d pos.ne']
  linarith [dist v₀ hv₀ h₀ hh₀, dist v' hv' h' hh', div_le_div_of_nonneg_right hP pos.le, show d = η/8 from rfl]

lemma estimate_local (Ω : Plaque S) (j : ℝ) (pos : 0 < c*t)
    (hη : 0 < η) (v : Speeds S) (hv : ∀ i, 0 < v i) (h : Hue S) :
    ∃ V ∈ 𝓝 v, ∃ H ∈ 𝓝 h, ∃ δ > 0,
      ∀ v₀ ∈ V, ∀ h₀ ∈ H, ∀ v' ∈ V, ∀ h' ∈ H,
        ∀ P P', P' ≤ P →
          estimate Ω h'.2 t j c η v' h'.1 (P' + δ) ≤ estimate Ω h₀.2 t j c (η/2) v₀ h₀.1 P :=
  localize (fun e v (h : Hue S) => estimate Ω h.2 t j c e v h.1)
    pos hη (fun _ _ _ => estimate_affine _ _ _) (estimate_cont hv)

/-- Lower a nearby admissible direction slightly, to bracket a
whole neighborhood. -/
private lemma lower {X : Type} [Finite X] {w : X → ℝ} (pos : ∀ i, 0 < w i)
    {P : (X → ℝ) → Prop} (h : ∃ᶠ x in 𝓝 w, P x)
    {B} (hB : B ∈ 𝓝 w) {u : ℝ} (hu : 1 < u) :
    ∃ s : ℝ, 1/u < s ∧ ∃ x, P x ∧ s • x ∈ B ∧
      ∀ᶠ v in 𝓝 w, s • x ≤ v ∧ v ≤ u • s • x := by
  have up := zero_lt_one.trans hu
  have cont := (continuous_fst.smul continuous_snd).continuousAt (x := ((1:ℝ), w))
  have ev := cont.eventually_mem (s := B) (by simpa)
  rw [nhds_prod_eq] at ev
  obtain ⟨V,hV,H,hH,mem⟩ := mem_prod_iff.mp ev
  have ex : ∀ᶠ s in 𝓝[<] (1 : ℝ), s ∈ V ∧ s ∈ Set.Ioo (1/u) 1 := by
    exact (eventually_mem_set.mpr (mem_nhdsWithin_of_mem_nhds hV)).and
      (Ioo_mem_nhdsLT ((div_lt_one up).mpr hu))
  obtain ⟨s,vs,lo,hi⟩ := ex.exists

  have ok : ∀ᶠ x in 𝓝 w, ∀ i, s * x i < w i ∧ w i < u * (s * x i) := by
    refine eventually_all.mpr fun i => ?_
    have c := (continuous_apply i).continuousAt (x := w)
    exact ((c.const_mul s).eventually (gt_mem_nhds (by nlinarith [pos i]))).and
      (((c.const_mul s).const_mul u).eventually
        (lt_mem_nhds (by
          beta_reduce
          rw [← mul_assoc]
          exact lt_mul_of_one_lt_left (pos i) ((div_lt_iff₀' up).mp lo))))
  obtain ⟨x,hx,memX,good⟩ := (h.and_eventually ((eventually_mem_set.mpr hH).and ok)).exists
  refine ⟨s, lo, x, hx, mem (a := (s,x)) ⟨vs, memX⟩, ?_⟩
  have bind : ∀ᶠ v in 𝓝 w, ∀ i, v i ∈ Set.Ioo (s*x i) (u*(s*x i)) :=
    eventually_all.mpr fun i =>
      (continuous_apply i).continuousAt.eventually (Ioo_mem_nhds (good i).1 (good i).2)
  exact bind.mono fun _ hv => ⟨fun i => (hv i).1.le, fun i => (hv i).2.le⟩

private lemma native_lower {v : Speeds S} {s J : ℝ}
    (law : (atSpeed b v b.j).Law C r) (hs : 0 < s) (hJ : 0 < J) :
    (atSpeed b (s • v) J).Law C (s*r) := by
  have n : S.clock.Native p (a.order false) v := law.native
  refine ⟨law.ne, law.ordinary, law.compact, mul_pos hs law.pos, ?_,
    fun i => mul_le_mul_of_nonneg_left (law.lower i) hs.le, hJ⟩
  refine ⟨fun i => mul_pos hs (n.pos i),
    n.pairwise.imp (fun h => mul_lt_mul_of_pos_left h hs), ?_⟩
  intro i i'
  change s * v _ < _ * (s * v _)
  rw [mul_left_comm _ s]
  exact mul_lt_mul_of_pos_left (n.ratio i i') hs

lemma sandwich
    (pos : ∀ i, 0 < b.w i)
    (law : ∃ᶠ v in 𝓝 b.w, (atSpeed b v b.j).Law C r)
    (hj : 0 < j) (lt : j < b.j) {B} (hB : B ∈ 𝓝 b.w) :
    ∃ u : ℚ, 1 ≤ (u : ℝ) ∧
      ∃ v₀ ∈ B, ∃ j₀ > j, (u : ℝ) * j₀ = b.j ∧
        (∀ᶠ v in 𝓝 b.w, v₀ ≤ v ∧ v ≤ (u : ℝ) • v₀) ∧
        ∃ r₀, (atSpeed b v₀ j₀).Law C r₀ ∧
          ∀ (D : Daylight S) x A, b.j ≤ D.apertureX b.root C r x A → j₀ ≤ D.apertureX b.root C r₀ x A := by
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn ((one_lt_div hj).mpr lt)
  have up := zero_lt_one.trans hu
  obtain ⟨s,hs,x,lx,hx,ev⟩ := lower pos law hB hu
  have sp := (one_div_pos.mpr up).trans hs
  have jl : j < b.j/(u:ℝ) := (lt_div_iff₀' up).mpr ((lt_div_iff₀ hj).mp hu')
  refine ⟨u,hu.le,_,hx,_,jl,mul_div_cancel₀ _ up.ne',ev,_,native_lower lx sp (hj.trans jl),?_⟩
  intro D x' A h
  refine (div_le_iff₀' up).mpr ?_
  refine (le_mul_of_one_le_left (hj.trans lt).le ((div_lt_iff₀' up).mp hs).le).trans ?_
  refine (mul_le_mul_of_nonneg_left h (mul_pos up sp).le).trans ?_
  unfold Daylight.apertureX
  exact le_of_eq (by ring)

end OAI.NumberTheory.Langlands.LatticeModifications.Stack
