module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Separation.Hausdorff
public import OAI.Yamabe.Localization.SignDef
public import OAI.Yamabe.Manifolds.SpaceLocalDiffeomorphism
public import OAI.Yamabe.Manifolds.Riemannian.SmoothMetric
import OAI.Yamabe.Manifolds.Alternating.Basic
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ChartCalculus
import OAI.Yamabe.Manifolds.Form.Pullback
import OAI.Yamabe.Manifolds.ChangeOfVariables.Substitution
import OAI.Yamabe.Manifolds.Density.MetricMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace OAI

/-!
# Push and extend by zero

Topological helper for the sign inequality transfer.
-/

noncomputable section
public section

namespace Yamabe.Localization.Sign

open Set Filter Topology

variable {X Y Z : Type} [Zero Z]

def push (q : X → Y) (U : Set X) (f : X → Z) (y : Y) : Z := by
  classical exact if h : y ∈ q '' U then f h.choose else 0

variable {q : X → Y} {U : Set X}

theorem push_apply (hi : InjOn q U) (f : X → Z) {x : X} (hx : x ∈ U) :
    push q U f (q x) = f x := by
  have h := mem_image_of_mem q hx
  unfold push
  rw [dite_eq_left h]
  exact congrArg f (hi h.choose_spec.1 hx h.choose_spec.2)

theorem push_zero (f : X → Z) {y : Y} (h : y ∉ q '' U) : push q U f y = 0 := by
  unfold push
  rw [dite_eq_right h]

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [CompactSpace X] [T2Space Y]

theorem push_props (hU : IsOpen U) (hi : InjOn q U)
    (hq : ∀ x ∈ U, map q (𝓝 x) = 𝓝 (q x))
    {f : X → Z} (hf : Continuous f) (hs : tsupport f ⊆ U) :
    Continuous (push q U f) ∧ tsupport (push q U f) ⊆ q '' U := by
  have hs' : tsupport (push q U f) ⊆ q '' U := by
    have hc : IsCompact (tsupport f) := isClosed_closure.isCompact
    have hqc : ContinuousOn q (tsupport f) := by
      intro x hx
      have ha : ContinuousAt q x := (hq x (hs hx)).le
      exact ha.continuousWithinAt
    refine Subset.trans ?_ (image_mono hs)
    apply closure_minimal _ (hc.image_of_continuousOn hqc).isClosed
    intro y hy
    have him : y ∈ q '' U := by
      by_contra h
      exact hy (push_zero f h)
    obtain ⟨x, hx, rfl⟩ := him
    apply mem_image_of_mem
    apply subset_tsupport
    exact fun h => hy ((push_apply hi f hx).trans h)
  refine ⟨continuous_iff_continuousAt.mpr ?_, hs'⟩
  intro y
  by_cases hy : y ∈ q '' U
  · obtain ⟨x, hx, rfl⟩ := hy
    unfold ContinuousAt
    rw [push_apply hi f hx, ← hq x hx, tendsto_map'_iff]
    exact Tendsto.congr' (by
      filter_upwards [hU.mem_nhds hx] with z hz using (push_apply hi f hz).symm)
      (hf.continuousAt (x := x))
  · have he : push q U f =ᶠ[𝓝 y] 0 :=
      notMem_tsupport_iff_eventuallyEq.mp (mt (@hs' y) hy)
    exact continuousAt_const.congr he.symm

end Yamabe.Localization.Sign

end
end
end OAI

namespace OAI

/-!
# Transfer of sign inequality

Transport the test through an open embedding and extend by zero.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Localization.Sign

open Manifolds Set Filter MeasureTheory
open scoped Topology Yamabe.NormedInstances

venues X E
venues Y F

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
public theorem plot
    {g : Riemannian Y} {U : Set Y} {l : Y → Set (Alternating F ℝ 2)}
    {f : Y → Alternating F ℝ 2 → ℝ} {s e : Y → ℝ} (h : SignTest g U l f s e)
    {x : X} {q : X → Y} {w : Form X ℝ 2}
    (hx : q x ∈ U) (hq : LocalDiffeomorphismAt ⊤ q x)
    (hw : ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ w x)
    (ha : ∀ᶠ y in 𝓝 x, w y ∈ Alternating.pull (diff q y) '' l (q y)) :
    let b := fun y => f (q y) (Alternating.pull (diff q y).inverse (w y))
    SmoothAt 1 b x ∧ ∀ v, diff b x v ^ 2 ≤ Riemannian.pull q g x v v * e (q x) := by
  intro b
  obtain ⟨r, hr⟩ := hq
  have hx' := hr.eq
  let W := pullForm r w
  have hW : ((1 : VectorBundle Y ℝ).forms 2).SmoothSectionAt ⊤ W (q x) := by
    apply Bundle.SmoothSectionAt.pullForm_one _ (hr.inv_smoothAt.of_le le_top)
    simpa only [hx']
  have W_apply : ∀ᶠ y in 𝓝 x, W (q y) = Alternating.pull (diff q y).inverse (w y) := by
    filter_upwards [hr.eventually, hr.left] with y hy hl
    change Alternating.pull (diff r _) (w (r (q y))) = _
    have hd : diff r (q y) = (diff q y).inverse :=
      (ContinuousLinearMap.inverse_equiv (hy.of_le le_top).diffEquiv).symm
    rw [hl, hd]
  have haxis : ∀ᶠ y in 𝓝 (q x), W y ∈ l y := by
    rw [← hr.localDiffeomorphismAt.map_nhds_eq, eventually_map]
    filter_upwards [ha, W_apply, hr.eventually] with y hy he hi
    obtain ⟨z, hz, hz'⟩ := hy
    have hd : (diff q y).IsInvertible := ⟨(hi.of_le le_top).diffEquiv, rfl⟩
    rwa [he, ← hz', ← Alternating.pull_comp, hd.self_comp_inverse, Alternating.pull_id]
  obtain ⟨h1, h2⟩ := h.eval (q x) hx W hW haxis
  have he : b =ᶠ[𝓝 x] (fun y => f y (W y)) ∘ q :=
    W_apply.mono fun _ hy => congrArg _ hy.symm
  have hq1 : SmoothAt 1 q x := hr.smoothAt.of_le le_top
  refine ⟨(h1.comp hq1).congr_of_eventuallyEq he, fun v => ?_⟩
  rw [diff_congr he, diff_comp h1 hq1]
  exact h2 _

def pushSignal (q : X → Y) (U : Set X) (f : X → Alternating E ℝ 2 → ℝ) :
    Y → Alternating F ℝ 2 → ℝ :=
  push q U (fun x z => f x (Alternating.pull (diff q x) z))

variable {g : Riemannian X} {h : Riemannian Y} {U : Set X} {V : Set Y}
  {l : X → Set (Alternating E ℝ 2)} {k : Y → Set (Alternating F ℝ 2)}
  {q : X → Y} {f : X → Alternating E ℝ 2 → ℝ} {s e : X → ℝ}

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F]
    [MeasurableSpace Y] [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y]
    [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
lemma pushSignal_apply (hi : InjOn q U) {x : X} (hx : x ∈ U) (z : Alternating F ℝ 2) :
    pushSignal q U f (q x) z = f x (Alternating.pull (diff q x) z) :=
  congrFun (push_apply hi _ hx) z

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Derivative bound for pushforward, on the image. -/
lemma pushSignal_eval
    (t : SignTest g U l f s e) (hU : IsOpen U) (hi : InjOn q U)
    (hax : ∀ x ∈ U, ∀ z ∈ k (q x), Alternating.pull (diff q x) z ∈ l x)
    {x : X} (hx : x ∈ U) (hq : LocalDiffeomorphismAt ⊤ q x)
    (hm : Riemannian.pull q h x = g x) {w : Form Y ℝ 2}
    (hw : ((1 : VectorBundle Y ℝ).forms 2).SmoothSectionAt ⊤ w (q x))
    (ha : ∀ᶠ y in 𝓝 (q x), w y ∈ k y) :
    let b := fun y => pushSignal q U f y (w y)
    SmoothAt 1 b (q x) ∧ ∀ v, diff b (q x) v ^ 2 ≤ h (q x) v v * push q U e (q x) := by
  intro b
  have hqw := hw.pullForm_one (hq.smoothAt.of_le le_top)
  have hmem : ∀ᶠ z in 𝓝 x, pullForm q w z ∈ l z := by
    filter_upwards [hU.mem_nhds hx, hq.smoothAt.continuousAt.eventually ha]
    exact fun z hz hw => hax z hz _ hw
  obtain ⟨ha1, ha2⟩ := t.eval x hx (pullForm q w) hqw hmem
  have he : b ∘ q =ᶠ[𝓝 x] fun z => f z (pullForm q w z) :=
    (eventually_mem_set.mpr (hU.mem_nhds hx)).mono fun z hz => pushSignal_apply hi hz _
  have hb0 := ha1.congr_of_eventuallyEq he
  have hb : SmoothAt 1 b (q x) := (hq.of_le le_top).smoothAt_comp_right_iff.mp hb0
  refine ⟨hb, ?_⟩
  intro v
  obtain ⟨u, rfl⟩ := (hq.of_le le_top).diff_bijective.surjective v
  change (diff b (q x) ∘L diff q x) u ^ 2 ≤ Riemannian.pull q h x u u * _
  rw [← diff_comp hb (hq.smoothAt.of_le le_top), diff_congr he, hm, push_apply hi e hx]
  exact ha2 u

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
lemma pushTest [CompactSpace X] (t : SignTest g U l f s e)
    (hU : IsOpen U) (hLA : ∀ x ∈ U, LocalDiffeomorphismAt ⊤ q x)
    (hi : InjOn q U) (hm : MapsTo q U V)
    (hmetric : EqOn (Riemannian.pull q h) g U)
    (haxis : ∀ x ∈ U, l x = Alternating.pull (diff q x) '' k (q x)) :
    SignTest h V k (pushSignal q U f) (push q U s) (push q U e) := by
  have hq := fun x hx => (hLA x hx).map_nhds_eq
  obtain ⟨hs, hss⟩ := push_props hU hi hq t.continuous_s t.tsupport_s
  obtain ⟨he, hes⟩ := push_props hU hi hq t.continuous_e t.tsupport_e
  have him := hm.image_subset
  have hax : ∀ x ∈ U, ∀ z ∈ k (q x), Alternating.pull (diff q x) z ∈ l x :=
    fun x hx z hz => (haxis x hx).symm ▸ mem_image_of_mem _ hz
  have hsq : ∀ y, ∀ z ∈ k y, pushSignal q U f y z ^ 2 = push q U s y := by
    intro y z hz
    by_cases hy : y ∈ q '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [pushSignal_apply hi hx, push_apply hi _ hx]
      exact t.sq _ hx _ (hax x hx z hz)
    · simp [pushSignal, push_zero _ hy]
  refine ⟨hs, hss.trans him, he, hes.trans him, ?_, fun y _ => hsq y, ?_, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ q '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [push_apply hi _ hx]
      exact t.e_nonneg x
    · exact (push_zero _ hy).ge
  · intro y _ z hz
    by_cases hy : y ∈ q '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [pushSignal_apply hi hx, pushSignal_apply hi hx, Alternating.pull_neg]
      exact t.neg _ hx _ (hax x hx z hz)
    · simp [pushSignal, push_zero _ hy]
  · intro y
    by_cases hy : y ∈ q '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      rw [push_apply hi _ hx, push_apply hi _ hx]
      exact t.near x
    · simp [push_zero _ hy]
  · intro y _ w hw ha
    by_cases hy : y ∈ q '' U
    · obtain ⟨x, hx, rfl⟩ := hy
      exact pushSignal_eval t hU hi hax hx (hLA x hx) (hmetric hx) hw ha
    -- Away from the image the transported signal is locally zero on axis.
    intro b
    have hy' : y ∉ tsupport (push q U s) := mt (@hss y) hy
    have hb : b =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [ha, notMem_tsupport_iff_eventuallyEq.mp hy'] with z hz hz'
      exact sq_eq_zero_iff.mp ((hsq z _ hz).trans hz')
    refine ⟨smoothAt_const.congr_of_eventuallyEq hb, fun v => ?_⟩
    rw [diff_congr hb, diff_const, push_zero _ hy]
    simp

omit [FiniteDimensional ℝ E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X]
    [Unparameterized X] [RegularModel X ⊤] [FiniteDimensional ℝ F] [T2Space Y] [SecondCountableTopology Y]
    [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] [RegularModel Y ⊤] in
lemma integral_push
    (hU : IsOpen U) (hi : InjOn q U) (cv : ChangeOfVariables g.volumeMeasure h.volumeMeasure q U (fun _ => 1))
    (hs : tsupport s ⊆ U) :
    ∫ y, push q U s y ∂h.volumeMeasure = ∫ x, s x ∂g.volumeMeasure := by
  calc
    _ = ∫ y in q '' U, push q U s y ∂h.volumeMeasure :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ => push_zero s)).symm
    _ = ∫ x in U, s x ∂g.volumeMeasure := by
      rw [cv.integral_image]
      refine setIntegral_congr_fun hU.measurableSet fun x hx => ?_
      simpa using push_apply hi s hx
    _ = _ :=
      setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun _ hx => of_not_not (fun hn => hx (hs (subset_tsupport _ hn))))

public theorem pull [CompactSpace X] [CompactSpace Y]
    {C δ : ℝ} (H : SignInequality h V k C δ)
    (_hg : Riemannian.SmoothMetric ⊤ g) (_hh : Riemannian.SmoothMetric ⊤ h)
    (hU : IsOpen U) (hLA : ∀ x ∈ U, LocalDiffeomorphismAt ⊤ q x)
    (hi : InjOn q U) (hm : MapsTo q U V)
    (hmetric : EqOn (Riemannian.pull q h) g U)
    (haxis : ∀ x ∈ U, l x = Alternating.pull (diff q x) '' k (q x)) :
    SignInequality g U l C δ := by
  rcases U.eq_empty_or_nonempty with hu | ⟨x, hx⟩
  · subst U; exact SignInequality.empty
  have cv : ChangeOfVariables g.volumeMeasure h.volumeMeasure q U (fun _ => 1) := by
    have hd := ((hLA x hx).of_le le_top).diffEquiv.toLinearEquiv.finrank_eq
    have hf : SmoothOn 1 q U := fun y hy => ((hLA y hy).smoothAt.of_le le_top).smoothWithin
    apply Riemannian.cov_isometry hd (uniqueDiffOnLeaves_of_isOpen hU) hU.measurableSet hf hi
    intro y hy
    rw [Riemannian.pullWithin, diffWithin_of_mem _ (hU.mem_nhds hy)]
    exact (hmetric hy).symm
  intro f s e t
  have hp := pushTest t hU hLA hi hm hmetric haxis
  have he := integral_push hU hi cv t.tsupport_e
  have hs := integral_push hU hi cv t.tsupport_s
  rw [← he, ← hs]
  exact H _ _ _ hp

end Yamabe.Localization.Sign

end
end OAI

namespace OAI

/-!
# Transfer sign test estimates under open embeddings
-/

set_option autoImplicit false

namespace Yamabe.Localization

open Manifolds Set Filter MeasureTheory
open scoped Topology Yamabe.NormedInstances

venues X E
venues Y F

public theorem SignInequality.pull [CompactSpace X] [CompactSpace Y]
    {g : Riemannian X} {h : Riemannian Y} {U : Set X} {V : Set Y}
    {l : X → Set (Alternating E ℝ 2)} {k : Y → Set (Alternating F ℝ 2)}
    {f : X → Y} {C δ : ℝ} (H : SignInequality h V k C δ)
    (hg : Riemannian.SmoothMetric ⊤ g) (hh : Riemannian.SmoothMetric ⊤ h)
    (hU : IsOpen U) (hLA : ∀ x ∈ U, LocalDiffeomorphismAt ⊤ f x)
    (hinj : InjOn f U) (hm : MapsTo f U V)
    (hmetric : EqOn (Riemannian.pull f h) g U)
    (haxis : ∀ x ∈ U, l x = Alternating.pull (diff f x) '' k (f x)) :
    SignInequality g U l C δ :=
  Sign.pull H hg hh hU hLA hinj hm hmetric haxis

omit [FiniteDimensional ℝ E] [MeasurableSpace X] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [BorelSpace X] [Unparameterized X] [FiniteDimensional ℝ F] [MeasurableSpace Y]
    [T2Space Y] [SecondCountableTopology Y] [LocallyCompactSpace Y] [BorelSpace Y] [Unparameterized Y] in
/-- Evaluation on a plot (local diffeomorphism germ). -/
public theorem SignTest.plot
    {g : Riemannian Y} {U : Set Y} {l : Y → Set (Alternating F ℝ 2)}
    {f : Y → Alternating F ℝ 2 → ℝ} {s e : Y → ℝ} (h : SignTest g U l f s e)
    {x : X} {q : X → Y} {w : Form X ℝ 2}
    (hx : q x ∈ U) (hq : LocalDiffeomorphismAt ⊤ q x)
    (hw : ((1 : VectorBundle X ℝ).forms 2).SmoothSectionAt ⊤ w x)
    (ha : ∀ᶠ y in 𝓝 x, w y ∈ Alternating.pull (diff q y) '' l (q y)) :
    let b := fun y => f (q y) (Alternating.pull (diff q y).inverse (w y))
    SmoothAt 1 b x ∧ ∀ v, diff b x v ^ 2 ≤ Riemannian.pull q g x v v * e (q x) :=
  Sign.plot h hx hq hw ha

end Yamabe.Localization

end OAI
