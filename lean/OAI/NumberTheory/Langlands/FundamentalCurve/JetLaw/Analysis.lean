module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Law
public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.Control
public import OAI.NumberTheory.Langlands.Profile.Mass

/-!
# Continuity and integration of local colength under the control estimate
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open Combinatorics.Langlands

open ArithmeticIntersections TimeGroup _root_.MeasureTheory

variable {R : Arith} {A : R.Bundle} {P : PrimePlaces R}

open Filter
open scoped Topology

variable {Z : Type*} [TopologicalSpace Z]

private lemma small {f : ℝ → ℝ} (hf : Continuous f)
    {ε} (he : f 0 < ε) : ∃ δ > 0, f δ < ε :=
  ((eventually_mem_nhdsWithin.and
      (hf.continuousAt.continuousWithinAt (s := Set.Ioi 0) |>.eventually (gt_mem_nhds he))).exists)

lemma Probe.ContinuousFamily.eventually_near {X : Z → Probe A} (h : ContinuousFamily X)
    {b ε} (hb : 0 ≤ b) (he : 0 < ε) (z : Z) :
    ∀ᶠ z' in 𝓝 z, Near b ε (X z) (X z') := by
  cases h with
  | cuts heq =>
    obtain ⟨δ, hd, hd'⟩ := small (f := (b * ·)) (by fun_prop) (ε := ε) (by simpa using he)
    filter_upwards [Metric.equicontinuousAt_iff_right.mp (heq z) _ hd] with z' hz'
    exact .cuts fun n => (mul_le_mul_of_nonneg_left (hz' n).le hb).trans hd'.le
  | @marks x hc =>
    have hc' : Continuous fun z' => |x z - x z'| * A.rank := by fun_prop
    filter_upwards [(hc'.continuousAt (x := z)).eventually (gt_mem_nhds (a := ε) (by simpa using he))]
      with z' hz'
    exact .marks hz'.le

private lemma cost_cont {ι : Type*} (e : LatExpr ι) {f : Z → ℝ} (hf : Continuous f) :
    Continuous (fun z => e.cost (fun _ => f z)) := by
  induction e with
  | leaf => exact hf
  | sup _ _ ha hb | inf _ _ ha hb => exact ha.add hb

namespace Control

variable {γ : ReturnGerm P} (h : Control γ A)
include h

private lemma continuous_fin {b : Z → ℝ} (hb : ∀ z, 0 ≤ b z) (hc : Continuous b)
    {ι : Type} [Finite ι] (e : LatExpr ι)
    {X : ι → Z → Probe A} (hX : ∀ i, Probe.ContinuousFamily (X i)) :
    Continuous (fun z => colen γ (b z) e (fun i => X i z)) := by
  refine continuous_iff_continuousAt.mpr fun z => Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hd'⟩ := small (cost_cont e (f := fun t : ℝ => t) continuous_id)
    (ε := ε) (by rwa [e.cost_zero])
  have hc' := cost_cont e (f := fun z' => |b z - b z'| * A.rank + δ) (by fun_prop)
  filter_upwards [
    (hc'.continuousAt (x := z)).eventually (gt_mem_nhds (a := ε) (by simpa using hd')),
    eventually_all.mpr (fun i => (hX i).eventually_near (hb z) hd z)]
    with z' h1 h2
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (h.compare (hb z) (hb z') e (fun _ => δ) h2) h1

lemma continuous_colen {b : Z → ℝ} (hb : ∀ z, 0 ≤ b z) (hc : Continuous b)
    {ι : Type*} (e : LatExpr ι)
    {X : ι → Z → Probe A} (hX : ∀ i, Probe.ContinuousFamily (X i)) :
    Continuous (fun z => colen γ (b z) e (fun i => X i z)) := by
  obtain ⟨_, _, d, g, rfl⟩ := e.exists_finite
  simp only [colen_map]
  exact h.continuous_fin hb hc d (X := X ∘ g) (fun i => hX _)

variable [MeasurableSpace Z] [BorelSpace Z]

private lemma measurable_fin {b : Z → ℝ} (hb : ∀ z, 0 ≤ b z) (hc : Measurable b)
    {ι : Type} [Finite ι] (e : LatExpr ι)
    {X : ι → Z → Probe A} (hX : ∀ i, Probe.Regular (X i)) :
    Measurable (fun z => colen γ (b z) e (fun i => X i z)) := by
  have aux (i : ι) :
      ∃ y : Z → ℝ, Measurable y ∧
      ∃ Y : Z × ℝ × (ι → ℝ) → Probe A, Probe.ContinuousFamily Y ∧
        ∀ z t m, m i = y z → X i z = Y (z,t,m) := by
    generalize hx : X i = x
    cases (hx ▸ hX i : Probe.Regular x) with
    | @marks f hf =>
      exact ⟨f, hf, _, .marks (x := fun v => v.2.2 i) (by fun_prop),
        fun _ _ _ h => congrArg _ h.symm⟩
    | @cuts f hf =>
      exact ⟨fun _ => 0, measurable_const, _, .cuts (X := fun v => f v.1)
        (fun v => Metric.equicontinuousAt_iff_right.mpr fun ε he =>
          (continuous_fst.tendsto v).eventually
            (Metric.equicontinuousAt_iff_right.mp (hf _) ε he)), fun _ _ _ _ => rfl⟩
  choose y hym Y hY hXY using aux
  let k : Z → Z × ℝ × (ι → ℝ) := fun z => (z, b z, fun i => y i z)
  have hk : Measurable k := measurable_id.prodMk (hc.prodMk (Measurable.of_eval hym))
  have hF := (h.continuous_fin (b := fun v => max v.2.1 0)
    (fun _ => le_max_right _ _) (by fun_prop) e hY).measurable.comp hk
  refine Eq.mp (congrArg Measurable ?_) hF
  funext z
  have he : (fun i => X i z) = fun i => Y i (k z) := funext fun i => hXY i _ _ _ rfl
  change colen γ (max (b z) 0) e _ = _
  rw [he, max_eq_left (hb z)]

lemma measurable_colen {b : Z → ℝ} (hb : ∀ z, 0 ≤ b z) (hc : Measurable b)
    {ι : Type*} (e : LatExpr ι)
    {X : ι → Z → Probe A} (hX : ∀ i, Probe.Regular (X i)) :
    Measurable (fun z => colen γ (b z) e (fun i => X i z)) := by
  obtain ⟨_, _, d, g, rfl⟩ := e.exists_finite
  simp only [colen_map]
  exact h.measurable_fin hb hc d (X := X ∘ g) (fun i => hX _)

end Control

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma density_nonneg {ι : Type*} (γ : ReturnGerm P) (f : Profile G)
    (e : LatExpr ι) (X : ι → TimeGroup G → Probe A) (z : TimeGroup G) :
    0 ≤ density γ f e X z :=
  div_nonneg (gap_nonneg ..) (scale_pos z).le

namespace Control

variable {γ : ReturnGerm P} (h : Control γ A)
include h

omit [Group G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
lemma density_le {ι : Type*} (f : Profile G)
    (e : LatExpr ι) (X : ι → TimeGroup G → Probe A) (z : TimeGroup G) :
    density γ f e X z ≤ f z * A.rank := by
  obtain ⟨_, _, d, g, rfl⟩ := e.exists_finite
  rw [density, colen_map, div_le_iff₀ (scale_pos z), mul_right_comm]
  exact h.upper (mul_nonneg (f.nonneg_apply z) (scale_pos z).le) _ _

lemma integrable_density {ι : Type*} (f : Profile G) (e : LatExpr ι)
    {X : ι → TimeGroup G → Probe A} (hX : ∀ i, Probe.Regular (X i)) :
    Integrable (density γ f e X) (kappa G) := by
  apply (f.integrable.mul_const A.rank).mono'
  · exact ((h.measurable_colen (fun z => mul_nonneg (f.nonneg_apply z) (scale_pos z).le)
      (f.measurable.mul continuous_scale.measurable) e hX).div continuous_scale.measurable
      ).aestronglyMeasurable
  · exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (density_nonneg ..)]
      exact h.density_le ..

omit h in
private lemma cost_integral {α ι : Type*} [MeasurableSpace α] {μ : Measure α} (e : LatExpr ι)
    {f : ι → α → ℝ} (hf : ∀ i, Integrable (f i) μ) :
    Integrable (fun z => e.cost (fun i => f i z)) μ ∧
    (∫ z, e.cost (fun i => f i z) ∂μ) = e.cost (fun i => ∫ z, f i z ∂μ) := by
  induction e with
  | leaf i => exact ⟨hf i, rfl⟩
  | sup _ _ ha hb | inf _ _ ha hb =>
    exact ⟨ha.1.add hb.1, (integral_add ha.1 hb.1).trans (congrArg₂ _ ha.2 hb.2)⟩

lemma total_compare {ι : Type} {f : Profile G} (g : Profile G) (e : LatExpr ι)
    {X Y : ι → TimeGroup G → Probe A} (hX : ∀ i, Probe.Regular (X i))
    (hY : ∀ i, Probe.Regular (Y i)) (d : ι → ℝ)
    (hd : ∀ i, Close f (d i) (X i) (Y i)) :
    |total γ f e X - total γ g e Y| ≤ e.cost (fun i => dist f g * A.rank + d i) := by
  choose u ui ud uh using hd
  let v i z := |f z - g z| * A.rank + u i z
  have hs := ((f.integrable.sub g.integrable).abs).mul_const A.rank
  obtain ⟨hci, hc⟩ := cost_integral (f := v) e (fun i => hs.add (ui i))
  have hi := h.integrable_density f e hX
  have hj := h.integrable_density g e hY
  unfold total
  rw [← integral_sub hi hj]
  apply (abs_integral_le_integral_abs ..).trans
  refine (integral_mono (hi.sub hj).abs hci (fun z => ?_)).trans ?_
  · change |density γ f e X z - density γ g e Y z| ≤ _
    rw [density, density, ← sub_div, abs_div, abs_of_pos (scale_pos z),
      div_le_iff₀ (scale_pos z)]
    apply (h.compare (mul_nonneg (f.nonneg_apply z) (scale_pos z).le)
      (mul_nonneg (g.nonneg_apply z) (scale_pos z).le)
      e _ (fun i => uh i z)).trans
    rw [e.cost_hom (· * scale z) (fun a b => add_mul a b _)]
    exact le_of_eq (congrArg _ (funext fun i => by
      change _ = (|f z - g z| * A.rank + u i z) * scale z
      rw [add_mul, mul_right_comm _ A.rank, ← sub_mul, abs_mul, abs_of_pos (scale_pos z)]))
  · rw [hc]
    refine e.cost_mono fun i => ?_
    apply (integral_add hs (ui i)).le.trans
    rw [integral_mul_const, Profile.dist_eq]
    exact add_le_add le_rfl (ud i)

end Control

namespace Close

lemma cuts (f : Profile G) {X Y : TimeGroup G → ℝ → A.Cut} {r : ℝ}
    (h : ∀ z n, dist (X z n) (Y z n) ≤ r) :
    Close f (f.mass * r) (fun z => .cut (X z)) (fun z => .cut (Y z)) := by
  refine ⟨fun z => f z * r, f.integrable.mul_const r, (integral_mul_const ..).le, ?_⟩
  intro z
  rw [mul_right_comm _ r]
  exact .cuts fun _ => mul_le_mul_of_nonneg_left (h ..)
    (mul_nonneg (f.nonneg_apply _) (scale_pos _).le)

lemma steps (f g g' : Profile G) :
    Close (A := A) f (dist g g' * A.rank)
      (fun z => .mark (g z * scale z)) (fun z => .mark (g' z * scale z)) := by
  rw [Profile.dist_eq]
  refine ⟨fun z => |g z - g' z| * A.rank,
    (g.integrable.sub g'.integrable).abs.mul_const _, (integral_mul_const ..).le, ?_⟩
  intro z
  apply Probe.Near.marks
  rw [← sub_mul, abs_mul, abs_of_pos (scale_pos z), mul_right_comm]

lemma refl (f : Profile G) (X : TimeGroup G → Probe A) : Close f 0 X X := by
  refine ⟨fun _ => 0, integrable_zero .., (integral_zero ..).le, fun z => ?_⟩
  cases X z with
  | cut => exact .cuts (by simp)
  | mark => exact .marks (by simp)

end Close

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
