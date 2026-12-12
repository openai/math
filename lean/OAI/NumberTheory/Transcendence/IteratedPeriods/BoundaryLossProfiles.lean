module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.TwoChartPuncturedPlane
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitGeometry

/-!
# Boundary loss profiles on a punctured plane

A profile satisfies seam compatibility and a circle submean inequality.
The upper envelope of an ultralimit family inherits the profile laws.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open OAI.Analysis.Harmonic Schanuel CAT MeasureTheory Metric
open scoped Topology OAI.Analysis.Harmonic

variable {X Y : Type*} [MetricSpace X] [WSpace X] [MetricSpace Y] [WSpace Y]

namespace TwoChartPuncturedPlane

/-- Loss at a test target y (last argument) with rim anchor x (penultimate). -/
structure IsBoundaryLossProfile (I : TwoChartPuncturedPlane) (G : ℂ → ℝ) (g : Fin 3 → X ≃ᵢ X)
    (L : Bool → ℂ → X → X → ℝ) : Prop where
  nonneg (i : Bool) : ∀ z ∈ I.puncturedChart i, ∀ x y, 0 ≤ L i z x y
  lip (i : Bool) : ∀ z ∈ I.puncturedChart i, ∀ x y x' y',
    |L i z x y - L i z x' y'| ≤ dist x x' + dist y y'
  seam : ∀ z ∈ I.puncturedChart true, z ∈ I.puncturedChart false → ∀ x y,
    L false z x (g (I.overlapTag z) y) = L true z x y
  growth (x y : X) : ∃ M, ∀ i, ∀ z ∈ I.puncturedChart i, L i z x y ≤ M * √(G z)
  rim (x : X) : ∀ ε > 0, ∃ ρ > (1 : ℝ), ∀ z ∈ I.puncturedChart true,
    ‖z‖ < ρ → L true z x x ≤ ε
  submean (i : Bool) (q : ℂ → ℂ) :
    AnalyticOnNhd ℂ q (closedBall 0 1) → Set.MapsTo q (closedBall 0 1) (I.puncturedChart i) →
    ∀ (x : X) (u : C(Circle, X)) (a : Circle → ℝ), Continuous a →
      (∀ ζ : Circle, L i (q ζ) x (u ζ) ≤ a ζ) →
      L i (q 0) x (wCenter u) ≤ ∫ ζ, a ζ ∂circleMeasure

end TwoChartPuncturedPlane

section convex
open scoped unitInterval
variable [Space X]

lemma wCenter_eq_chord_of_mean_eq (x y : X) (s : C(Circle, I)) (t : I)
    (ht : (∫ ζ, (s ζ : ℝ) ∂circleMeasure) = t) (u : C(Circle, X))
    (hu : ∀ ζ, u ζ = chord x y (s ζ)) :
    wCenter u = chord x y t := by
  apply eq_chord
  · refine (wCenter_dist_le u x).trans ?_
    simp_rw [hu, dist_chord_left]
    rw [integral_mul_const, ht]
  · refine (wCenter_dist_le u y).trans ?_
    simp_rw [hu, dist_chord_right]
    rw [integral_mul_const, integral_sub (integrable_const _) (loop_integrable (by fun_prop)), ht]
    simp

/-- Loop with specified mean in [0,1], touching an endpoint. -/
private lemma exists_circleParameter (t : I) : ∃ s : C(Circle, I),
    (∫ ζ, (s ζ : ℝ) ∂circleMeasure) = t ∧ ∃ ζ, s ζ = 0 ∨ s ζ = 1 := by
  let r := min (t : ℝ) (1 - t)
  have hr : 0 ≤ r := le_min t.2.1 (sub_nonneg.mpr t.2.2)
  have low : r ≤ t := min_le_left ..
  have high : r ≤ 1 - t := min_le_right ..
  have hs (ζ : Circle) : (t : ℝ) + r * (ζ : ℂ).re ∈ I := by
    have h := Complex.abs_re_le_norm ζ
    rw [Circle.norm_coe, abs_le] at h
    constructor
    · linear_combination low + r * h.1
    · linear_combination high + r * h.2
  refine ⟨⟨fun ζ => ⟨_, hs ζ⟩, by fun_prop⟩, ?_, ?_⟩
  · have h := integral_mul_left_eq_self (μ := circleMeasure) (fun ζ => (ζ : ℂ).re) (-1)
    simp [integral_neg] at h
    change (∫ ζ, (t : ℝ) + r * (ζ : ℂ).re ∂circleMeasure) = t
    rw [integral_add (integrable_const _) (loop_integrable (by fun_prop)), integral_const_mul]
    have hz : ∫ a : Circle, (a : ℂ).re ∂circleMeasure = 0 := by linarith only [h]
    simp [hz]
  · rcases le_total (t : ℝ) (1 - t) with h | h
    · exact ⟨-1, .inl (Subtype.ext (by simp [r, min_eq_left h]))⟩
    · exact ⟨1, .inr (Subtype.ext (by simp [r, min_eq_right h]))⟩

lemma chordConvex_of_circleSubmean {f : X → ℝ} (hc : Continuous f)
    (hw : ∀ u : C(Circle, X), f (wCenter u) ≤ ∫ ζ, f (u ζ) ∂circleMeasure)
    (x y : X) (t : I) :
    f (chord x y t) ≤ (1 - (t : ℝ)) * f x + t * f y := by
  let d := f y - f x
  let F (τ : I) := f (chord x y τ) - τ * d
  have cF : Continuous F := by unfold F; fun_prop
  obtain ⟨τ, -, hτ⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty cF.continuousOn
  suffices F τ ≤ f x by
    have := (hτ (Set.mem_univ t)).trans this
    unfold F d at this
    linear_combination this
  obtain ⟨s, hs, ζ, hζ⟩ := exists_circleParameter τ
  have limitLoss : F (s ζ) = f x := by rcases hζ with h | h <;> simp [h, F, d]
  by_contra! h
  have cG : Continuous (fun w => F τ - F (s w)) := by fun_prop
  have gap : 0 < ∫ w, F τ - F (s w) ∂circleMeasure :=
    integral_pos_of_integrable_nonneg_nonzero cG (loop_integrable cG)
      (fun w => sub_nonneg.mpr (hτ (Set.mem_univ _)))
      (sub_pos.mpr (limitLoss.trans_lt h)).ne'
  let u : C(Circle, X) := ⟨fun w => chord x y (s w), by fun_prop⟩
  specialize hw u
  rw [wCenter_eq_chord_of_mean_eq x y s τ hs u (fun _ => rfl)] at hw
  rw [integral_sub (integrable_const _) (loop_integrable (by fun_prop)), integral_const] at gap
  simp only [probReal_univ, one_smul, F] at gap
  rw [integral_sub (loop_integrable (by fun_prop)) (loop_integrable (by fun_prop)),
    integral_mul_const, hs] at gap
  simp only [u, ContinuousMap.coe_mk] at hw
  linarith only [gap, hw]

end convex

namespace TwoChartPuncturedPlane

lemma mem_puncturedChart_of_norm_eq (I : TwoChartPuncturedPlane) {z : ℂ} (hz : ‖z‖ = I.radius) : z ∈ I.puncturedChart true := by
  constructor
  · apply I.closedBall_subset_chart
    rw [mem_closedBall, dist_zero_right, hz]
    linarith [I.two_le_radius]
  · change 1 < ‖z‖
    linarith [I.two_le_radius]

lemma isOpen_puncturedChart (I : TwoChartPuncturedPlane) (i) : IsOpen (I.puncturedChart i) :=
  (I.isOpen_chart i).inter (isOpen_lt continuous_const continuous_norm)

namespace IsBoundaryLossProfile

variable {I : TwoChartPuncturedPlane} {G : ℂ → ℝ} {g : Fin 3 → X ≃ᵢ X} {L : Bool → ℂ → X → X → ℝ}

lemma exists_outerBound (h : I.IsBoundaryLossProfile G g L) (hc : ContinuousOn G (I.puncturedChart true)) (x y : X) :
    ∃ a, ∀ z, ‖z‖ = I.radius → L true z x y ≤ a := by
  obtain ⟨M, hM⟩ := h.growth x y
  have hw : sphere 0 I.radius ⊆ I.puncturedChart true := fun z hz => I.mem_puncturedChart_of_norm_eq (by simpa using hz)
  obtain ⟨a, ha⟩ := (isCompact_sphere (0 : ℂ) I.radius).bddAbove_image
    (continuousOn_const (c := M) |>.mul (hc.mono hw).sqrt)
  exact ⟨a, fun z hz => (hM true z (I.mem_puncturedChart_of_norm_eq hz)).trans (ha ⟨z, by simpa, rfl⟩)⟩

lemma pull (h : I.IsBoundaryLossProfile G g L)
    {k : Fin 3 → Y ≃ᵢ Y} {f : Y → X} {s : ℝ}
    (hs : 0 < s) (hd : ∀ a b, dist (f a) (f b) * s = dist a b)
    (hw : WMap f) (hg : ∀ j a, f (k j a) = g j (f a)) :
    I.IsBoundaryLossProfile G k (fun i z a b => L i z (f a) (f b) * s) where
  nonneg i z hz a b := mul_nonneg (h.nonneg i z hz ..) hs.le
  lip i z hz a b a' b' := by
    rw [← sub_mul, abs_mul, abs_of_pos hs, ← hd, ← hd b, ← add_mul]
    exact mul_le_mul_of_nonneg_right (h.lip i z hz ..) hs.le
  seam z h1 h2 a b := by rw [hg, h.seam z h1 h2]
  growth a b := by
    obtain ⟨M, hM⟩ := h.growth (f a) (f b)
    exact ⟨M * s, fun i z hz => (mul_le_mul_of_nonneg_right (hM i z hz) hs.le).trans_eq
      (mul_right_comm ..)⟩
  rim a ε hε := by
    obtain ⟨ρ, hρ, H⟩ := h.rim (f a) _ (div_pos hε hs)
    exact ⟨ρ, hρ, fun z hz hz' => (le_div_iff₀ hs).mp (H z hz hz')⟩
  submean i q hq hm a u c hc hle := by
    let v : C(Circle, X) := ⟨_, hw.continuous.comp u.continuous⟩
    rw [hw.map u v (fun _ => rfl), ← le_div_iff₀ hs, ← integral_div]
    exact h.submean i q hq hm (f a) v _ (hc.div_const s) fun ζ => (le_div_iff₀ hs).mpr (hle ζ)

lemma lip_right (h : I.IsBoundaryLossProfile G g L) {i : Bool} {z : ℂ} (hz : z ∈ I.puncturedChart i) (x y y' : X) :
    |L i z x y - L i z x y'| ≤ dist y y' := by
  simpa using h.lip i z hz x y x y'

lemma convex [Space X] (h : I.IsBoundaryLossProfile G g L) {i : Bool} {z : ℂ} (hz : z ∈ I.puncturedChart i)
    (x y y' : X) (t : unitInterval) :
    L i z x (chord y y' t) ≤ (1 - (t : ℝ)) * L i z x y + t * L i z x y' := by
  have hc : LipschitzWith 1 (L i z x) := LipschitzWith.of_dist_le_mul fun a b => by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using h.lip_right hz x a b
  exact chordConvex_of_circleSubmean hc.continuous (fun u => h.submean i (fun _ => z)
    analyticOnNhd_const (fun _ _ => hz) x u _ (hc.continuous.comp u.continuous)
    (fun _ => le_rfl)) y y' t

end IsBoundaryLossProfile
end TwoChartPuncturedPlane

namespace TwoChartPuncturedPlane
open Filter

/-! ### Transport

Approximate copies of a W space with loop lifting. Also used with a constant
family, to dominate a profile by an upper semicontinuous one.
-/

/-- Inputs for transport. Family of spaces Y with profiles L for transitions k.
Representatives r of states should preserve distances, transitions and center
calculations in the ultralimit. Only need uniform growth and rim bounds at the
representatives. -/
structure LossProfileLimit (I : TwoChartPuncturedPlane) (G : ℂ → ℝ) (g : Fin 3 → X ≃ᵢ X)
    {ι : Type*} (U : Ultrafilter ι)
    (Y : ι → Type*) [∀ i, MetricSpace (Y i)] [∀ i, WSpace (Y i)] where
  k : ∀ i, Fin 3 → Y i ≃ᵢ Y i
  L : ∀ i, Bool → ℂ → Y i → Y i → ℝ
  r : X → ∀ i, Y i
  prof : ∀ᶠ i in (U : Filter ι), I.IsBoundaryLossProfile G (k i) (L i)
  iso (x y : X) :
    Tendsto (fun i => dist (r x i) (r y i)) U (𝓝 (dist x y))
  sync (j) (y : X) :
    Tendsto (fun i => dist (r (g j y) i) (k i j (r y i))) U (𝓝 0)
  loop (u : C(Circle, X)) : ∃ v : ∀ i, C(Circle, Y i),
    Tendsto (fun i => dist (r (wCenter u) i) (wCenter (v i))) U (𝓝 0) ∧
    ∀ (s : ι → Circle) ζ, Tendsto s U (𝓝 ζ) →
      Tendsto (fun i => dist (r (u ζ) i) (v i (s i))) U (𝓝 0)
  cont (b) : ContinuousOn G (I.puncturedChart b)
  growth (x y : X) : ∃ M, ∀ᶠ i in (U : Filter ι), ∀ b, ∀ z ∈ I.puncturedChart b,
    L i b z (r x i) (r y i) ≤ M * √(G z)
  rim (x : X) : ∀ ε > 0, ∃ ρ > (1 : ℝ), ∀ᶠ i in (U : Filter ι), ∀ z ∈ I.puncturedChart true,
    ‖z‖ < ρ → L i true z (r x i) (r x i) ≤ ε

namespace LossProfileLimit
variable {I : TwoChartPuncturedPlane} {G : ℂ → ℝ} {g : Fin 3 → X ≃ᵢ X}
  {ι : Type*} {U : Ultrafilter ι}
  {Z : ι → Type*} [∀ i, MetricSpace (Z i)] [∀ i, WSpace (Z i)]
  (d : I.LossProfileLimit G g U Z)

private def limitLoss (b : Bool) (w : ι → ℂ) (x y : X) : ℝ :=
  limUnder (U : Filter ι) (fun i => d.L i b (w i) (d.r x i) (d.r y i))

/-- Upper envelope: sup over drifting around z. -/
def upperEnvelope (b : Bool) (z : ℂ) (x y : X) : ℝ :=
  ⨆ w : {w : ι → ℂ // Tendsto w U (𝓝 z)}, d.limitLoss b w.1 x y

variable {b : Bool} {z : ℂ} {w : ι → ℂ}

private lemma eventually_mem_puncturedChart (hz : z ∈ I.puncturedChart b) (hw : Tendsto w U (𝓝 z)) :
    ∀ᶠ i in (U : Filter ι), w i ∈ I.puncturedChart b :=
  hw.eventually ((I.isOpen_puncturedChart b).eventually_mem hz)

-- Bounded limit along every drift, and a common growth bound.
private lemma exists_tendsto_limitLoss (x y : X) :
    ∃ M, ∀ (b : Bool), ∀ z ∈ I.puncturedChart b, ∀ (w : ι → ℂ), Tendsto w U (𝓝 z) →
      Tendsto (fun i => d.L i b (w i) (d.r x i) (d.r y i)) U (𝓝 (d.limitLoss b w x y)) ∧
      d.limitLoss b w x y ∈ Set.Icc 0 (M * √(G z)) := by
  obtain ⟨M, hM⟩ := d.growth x y
  refine ⟨M, ?_⟩
  intro b z hz w hw
  let f i := d.L i b (w i) (d.r x i) (d.r y i)
  have hb : ∀ᶠ i in (U : Filter ι), f i ∈ Set.Icc 0 (M * √(G (w i))) := by
    filter_upwards [eventually_mem_puncturedChart hz hw, hM, d.prof] with i hi hm hp
    exact ⟨hp.nonneg b _ hi .., hm b _ hi⟩
  have ht := (((d.cont b).continuousAt ((I.isOpen_puncturedChart b).mem_nhds hz)).tendsto.comp hw)
    |>.sqrt |>.const_mul M
  have hb' : ∀ᶠ i in (U : Filter ι), f i ∈ Set.Icc 0 (M * √(G z) + 1) := by
    filter_upwards [hb, ht.eventually_lt_const (lt_add_one _)] with i hi hi'
    exact ⟨hi.1, hi.2.trans hi'.le⟩
  obtain ⟨a, -, ha⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := M * √(G z) + 1)).ultrafilter_le_nhds'
    (U.map f) hb'
  have hf : Tendsto f U (𝓝 (d.limitLoss b w x y)) := tendsto_nhds_limUnder ⟨a, ha⟩
  exact ⟨hf, ge_of_tendsto hf (hb.mono (fun _ => And.left)),
    le_of_tendsto_of_tendsto hf ht (hb.mono (fun _ => And.right))⟩

private lemma tendsto_limitLoss (hz : z ∈ I.puncturedChart b) (hw : Tendsto w U (𝓝 z)) (x y : X) :
    Tendsto (fun i => d.L i b (w i) (d.r x i) (d.r y i)) U (𝓝 (d.limitLoss b w x y)) :=
  ((d.exists_tendsto_limitLoss x y).choose_spec b z hz w hw).1

private lemma le_upperEnvelope (hz : z ∈ I.puncturedChart b) (hw : Tendsto w U (𝓝 z)) (x y : X) :
    d.limitLoss b w x y ≤ d.upperEnvelope b z x y := by
  refine le_ciSup (f := fun w : {w : ι → ℂ // Tendsto w U (𝓝 z)} => d.limitLoss b w.1 x y)
    ?_ ⟨w, hw⟩
  obtain ⟨M, h⟩ := d.exists_tendsto_limitLoss x y
  use M * √(G z)
  rintro _ ⟨⟨w', hw'⟩, rfl⟩
  exact (h b z hz w' hw').2.2

private lemma upperEnvelope_le {x y : X} {a : ℝ}
    (h : ∀ w : ι → ℂ, Tendsto w U (𝓝 z) → d.limitLoss b w x y ≤ a) :
    d.upperEnvelope b z x y ≤ a := by
  have : Nonempty {w : ι → ℂ // Tendsto w U (𝓝 z)} :=
    ⟨⟨_, tendsto_const_nhds⟩⟩
  exact ciSup_le fun w => h w.1 w.2

private lemma tendsto_limitLoss' (hz : z ∈ I.puncturedChart b) (hw : Tendsto w U (𝓝 z))
    {x y : X} {f h : ∀ i, Z i}
    (hf : Tendsto (fun i => dist (d.r x i) (f i)) U (𝓝 0))
    (hh : Tendsto (fun i => dist (d.r y i) (h i)) U (𝓝 0)) :
    Tendsto (fun i => d.L i b (w i) (f i) (h i)) U (𝓝 (d.limitLoss b w x y)) := by
  have hsum := hf.add hh
  rw [zero_add] at hsum
  refine (d.tendsto_limitLoss hz hw x y).congr_dist (squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ hsum)
  filter_upwards [eventually_mem_puncturedChart hz hw, d.prof] with i hi hp
  rw [Real.dist_eq]
  exact hp.lip b _ hi ..

/-- Test an eventually_outerBound-circle supremum using the upper envelope. -/
lemma eventually_outerBound {x y : X} {f h : ∀ i, Z i}
    (hf : Tendsto (fun i => dist (d.r x i) (f i)) U (𝓝 0))
    (hh : Tendsto (fun i => dist (d.r y i) (h i)) U (𝓝 0))
    {a : ℝ} (ha : ∀ z, ‖z‖ = I.radius → d.upperEnvelope true z x y ≤ a)
    {c : ℝ} (hc : a < c) :
    ∀ᶠ i in (U : Filter ι), ∀ z, ‖z‖ = I.radius → d.L i true z (f i) (h i) ≤ c := by
  suffices ∀ᶠ i in (U : Filter ι), ∀ z : sphere (0 : ℂ) I.radius, d.L i true z (f i) (h i) ≤ c from
    this.mono fun i hi z hz => hi ⟨z, by simpa⟩
  apply UL.compact_test
  intro s z hs
  have hz : ‖(z : ℂ)‖ = I.radius := by simp
  have hw := (continuous_subtype_val.tendsto z).comp hs
  have hzc := ((d.le_upperEnvelope (I.mem_puncturedChart_of_norm_eq hz) hw x y).trans (ha z hz)).trans_lt hc
  exact (d.tendsto_limitLoss' (I.mem_puncturedChart_of_norm_eq hz) hw hf hh).eventually (ge_mem_nhds hzc)

private lemma tendsto_dist_self (x : X) :
    Tendsto (fun i => dist (d.r x i) (d.r x i)) U (𝓝 0) := by simp

private lemma submean {q : ℂ → ℂ}
    (hq : AnalyticOnNhd ℂ q (closedBall 0 1))
    (hm : Set.MapsTo q (closedBall 0 1) (I.puncturedChart b))
    (x : X) (u : C(Circle, X)) (a : Circle → ℝ) (ha : Continuous a)
    (hb : ∀ ζ : Circle, d.upperEnvelope b (q ζ) x (u ζ) ≤ a ζ) :
    d.upperEnvelope b (q 0) x (wCenter u) ≤ ∫ ζ, a ζ ∂circleMeasure := by
  apply d.upperEnvelope_le
  intro w hw
  obtain ⟨v, hcenter, hedge⟩ := d.loop u
  let p i z := q z + (w i - q 0)
  have p0 i : p i 0 = w i := by simp [p]
  have hp {s : ι → ℂ} {z} (hz : z ∈ closedBall 0 1) (hs : Tendsto s U (𝓝 z)) :
      Tendsto (fun i => p i (s i)) U (𝓝 (q z)) := by
    simpa using ((hq z hz).continuousAt.tendsto.comp hs).add (hw.sub_const (q 0))
  have wet : ∀ᶠ i in (U : Filter ι), ∀ z : closedBall (0 : ℂ) 1, p i z ∈ I.puncturedChart b :=
    UL.compact_test fun _ z hs =>
      eventually_mem_puncturedChart (hm z.2) (hp z.2 ((continuous_subtype_val.tendsto z).comp hs))
  refine le_of_forall_pos_le_add fun ε hε =>
    le_of_tendsto (d.tendsto_limitLoss' (hm (by simp)) hw (d.tendsto_dist_self x) hcenter) ?_
  have edge : ∀ᶠ i in (U : Filter ι), ∀ ζ : Circle,
      d.L i b (p i ζ) (d.r x i) (v i ζ) < a ζ + ε := by
    apply UL.compact_test
    intro s ζ hs
    have hz : (ζ : ℂ) ∈ closedBall 0 1 := by simp
    have ht := hp hz ((continuous_subtype_val.tendsto ζ).comp hs)
    exact (d.tendsto_limitLoss' (hm hz) ht (d.tendsto_dist_self x) (hedge s ζ hs)).eventually_lt
      (((ha.tendsto ζ).comp hs).add_const ε)
      (((d.le_upperEnvelope (hm hz) ht x (u ζ)).trans (hb ζ)).trans_lt (lt_add_of_pos_right _ hε))
  filter_upwards [wet, edge, d.prof] with i hm' he hl
  rw [← p0]
  refine (hl.submean b (p i) (hq.add analyticOnNhd_const)
    (fun z hz => hm' ⟨z, hz⟩) _ _ _ (ha.add_const ε) (fun ζ => (he ζ).le)).trans_eq ?_
  rw [integral_add (loop_integrable ha) (integrable_const _)]
  simp

private lemma sub_upperEnvelope_le (hz : z ∈ I.puncturedChart b) (x y x' y' : X) :
    d.upperEnvelope b z x y - d.upperEnvelope b z x' y' ≤ dist x x' + dist y y' := by
  rw [sub_le_iff_le_add]
  apply d.upperEnvelope_le
  intro w hw
  refine le_trans ?_ (add_le_add le_rfl (d.le_upperEnvelope hz hw x' y'))
  rw [← sub_le_iff_le_add]
  refine le_of_tendsto_of_tendsto ((d.tendsto_limitLoss hz hw x y).sub (d.tendsto_limitLoss hz hw x' y'))
    ((d.iso x x').add (d.iso y y')) ?_
  filter_upwards [eventually_mem_puncturedChart hz hw, d.prof] with i hi hp
  exact le_of_abs_le (hp.lip b _ hi ..)

/-- Upper envelope is a profile upstairs. -/
lemma upperEnvelope_isBoundaryLossProfile : I.IsBoundaryLossProfile G g d.upperEnvelope where
  nonneg b z hz x y :=
    ((d.exists_tendsto_limitLoss x y).choose_spec b z hz _ tendsto_const_nhds).2.1.trans
      (d.le_upperEnvelope hz tendsto_const_nhds x y)
  lip _ _ hz x y x' y' := by
    refine abs_sub_le_iff.mpr ⟨d.sub_upperEnvelope_le hz .., ?_⟩
    rw [dist_comm x, dist_comm y]
    exact d.sub_upperEnvelope_le hz ..
  seam z h1 h2 x y := by
    unfold upperEnvelope
    apply iSup_congr
    rintro ⟨w, hw⟩
    apply tendsto_nhds_unique_of_eventuallyEq
      (d.tendsto_limitLoss' h2 hw (d.tendsto_dist_self x) (d.sync (I.overlapTag z) y)) (d.tendsto_limitLoss h1 hw x y)
    filter_upwards [eventually_mem_puncturedChart h1 hw, eventually_mem_puncturedChart h2 hw, d.prof, hw.eventually (I.eventuallyEq_overlapTag z h1.1 h2.1)]
      with i hi hi' hp ht
    rw [← ht]
    exact hp.seam _ hi hi' ..
  growth x y := by
    obtain ⟨M, h⟩ := d.exists_tendsto_limitLoss x y
    exact ⟨M, fun b z hz => d.upperEnvelope_le fun w hw => (h b z hz w hw).2.2⟩
  rim x ε hε := by
    obtain ⟨ρ, hρ, h⟩ := d.rim x ε hε
    refine ⟨ρ, hρ, fun z hz hz' => d.upperEnvelope_le fun w hw => le_of_tendsto (d.tendsto_limitLoss hz hw x x) ?_⟩
    filter_upwards [h, eventually_mem_puncturedChart hz hw, hw.norm.eventually_lt_const hz'] with i hi hi' hi''
    exact hi _ hi' hi''
  submean _ _ hq hm := d.submean hq hm

end LossProfileLimit

/-- Upper semicontinuous profile. -/
structure UpperBoundaryLossProfile (I : TwoChartPuncturedPlane) (G : ℂ → ℝ) (g : Fin 3 → X ≃ᵢ X)
    (L : Bool → ℂ → X → X → ℝ) : Prop extends I.IsBoundaryLossProfile G g L where
  upper (b) : ∀ z ∈ I.puncturedChart b, ∀ x y a, L b z x y < a → ∀ᶠ z' in 𝓝 z, L b z' x y < a

lemma IsBoundaryLossProfile.exists_upperSemicontinuousMajorant {I : TwoChartPuncturedPlane} {G : ℂ → ℝ} {g : Fin 3 → X ≃ᵢ X}
    {L : Bool → ℂ → X → X → ℝ}
    (h : I.IsBoundaryLossProfile G g L) (hc : ∀ b, ContinuousOn G (I.puncturedChart b)) :
    ∃ M, (∀ b, ∀ z ∈ I.puncturedChart b, ∀ x y, L b z x y ≤ M b z x y) ∧ I.UpperBoundaryLossProfile G g M := by
  let d : I.LossProfileLimit G g (hyperfilter ℕ) (fun _ => X) := {
    k := fun _ => g
    L := fun _ => L
    r := fun x _ => x
    prof := .of_forall fun _ => h
    iso := fun _ _ => tendsto_const_nhds
    sync := by simp
    loop := fun u => ⟨fun _ => u, by simp, fun s ζ hs => by
      simpa using (tendsto_const_nhds (x := u ζ)).dist ((u.continuous.tendsto ζ).comp hs)⟩
    cont := hc
    growth := fun x y => (h.growth x y).imp fun _ hM => .of_forall fun _ => hM
    rim := fun x ε hε => (h.rim x ε hε).imp fun _ hh => ⟨hh.1, .of_forall fun _ => hh.2⟩ }
  refine ⟨d.upperEnvelope, fun b z hz x y => ?_, d.upperEnvelope_isBoundaryLossProfile, fun b z hz x y a ha => ?_⟩
  · refine le_trans ?_ (d.le_upperEnvelope hz tendsto_const_nhds x y)
    exact ge_of_tendsto (d.tendsto_limitLoss hz tendsto_const_nhds x y) (.of_forall fun _ => le_rfl)
  obtain ⟨c, hc, hc'⟩ := exists_between ha
  have hlocal : ∀ᶠ z' in 𝓝 z, L b z' x y ≤ c := by
    by_contra! hf
    obtain ⟨w, hw, hw'⟩ := exists_seq_forall_of_frequently hf
    have hu := hw.mono_left Nat.hyperfilter_le_atTop
    exact hc.not_ge ((ge_of_tendsto (d.tendsto_limitLoss hz hu x y)
      (.of_forall fun n => (hw' n).le)).trans (d.le_upperEnvelope hz hu x y))
  filter_upwards [hlocal.eventually_nhds, (I.isOpen_puncturedChart b).eventually_mem hz] with z' he hz'
  exact lt_of_le_of_lt
    (d.upperEnvelope_le fun _ hw => le_of_tendsto (d.tendsto_limitLoss hz' hw x y) (hw.eventually he)) hc'

end TwoChartPuncturedPlane

end OAI.NumberTheory.Transcendence.IteratedPeriods
