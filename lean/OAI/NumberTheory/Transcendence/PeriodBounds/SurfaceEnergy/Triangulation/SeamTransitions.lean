module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.SeamCharts
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.DissectionTransfer
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PlaneOperators
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.SubdivisionBounds
import OAI.NumberTheory.Transcendence.Arcs.Surface.GeometryArea

/-!
# Changing charts across seams

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Continuing comparisons from Transfer (germ compatibility, patching,
diff), under the weaker compatibility of Stretch.
The main difficulty with Lipschitz transfer is the seam preimage.
Key: it lives on Lipschitz curves, and so does even **its graph**.
Thus, ruling out increased Lipschitz constant by projecting the
would-be bad part of the graph along the high-slope direction.
Uses in particular Arcs Surface Geometry Area for null images,
MetricMesh.Gauges for tread comparison, MetricVelocity.Links, MetricVelocity.Algebra.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff
open MeasureTheory
open scoped NNReal

universe u
variable {ι κ S : Type} [TopologicalSpace S]
variable {X : Type*} [MetricSpace X]

/-! ### Removal -/

/-- Sheared projection of (the graph of) distance to a reference value. -/
def slider (f : ℂ → X) (o : X) (δ : ℝ) (v : ℂ) (z : ℂ) : ℂ :=
  z - (dist (f z) o - δ) • v

-- On each slightly translated copy of the high-slope test segment ab,
-- distance to f(a) must cross up through an affine barrier of slope
-- strictly more than L. A crossing lifts to the graph at an exceptional
-- point. The sheared projection then recovers the translation parameter
-- (new start x), yielding a null set containing a neighborhood.
lemma removal {U : Set ℂ} (op : IsOpen U) (cv : Convex ℝ U)
    {f : ℂ → X} (cont : ContinuousOn f U)
    (B : Set ℂ) (small : ∀ o δ v, volume (slider f o δ v '' B) = 0)
    {L : ℝ≥0}
    (lip : ∀ z ∈ U, z ∉ B → ∀ᶠ w in 𝓝 z, dist (f w) (f z) ≤ L * dist w z) :
    LipschitzOnWith L f U := by
  refine LipschitzOnWith.of_dist_le_mul fun b hb a ha => ?_
  by_contra! bad
  obtain ⟨d, d₁, d₂⟩ := exists_between bad
  have dpos : 0 < d := lt_of_le_of_lt (by positivity) d₁
  obtain ⟨δ, δ₁, δ₂⟩ := exists_between (sub_pos.mpr d₂)
  let y x := (b - a) + x
  have yt : Tendsto y (𝓝 a) (𝓝 b) := by
    simpa [y] using (show Continuous y from continuous_const.add continuous_id).tendsto a
  have st : ∀ᶠ x in 𝓝 a, dist (f x) (f a) < δ :=
    ((cont.continuousAt (op.mem_nhds ha)).dist continuousAt_const).eventually
      (gt_mem_nhds (by simpa using δ₁))
  have en : ∀ᶠ x in 𝓝 a, δ < dist (f (y x)) (f a) - d :=
    yt.eventually ((((cont.continuousAt (op.mem_nhds hb)).dist
      continuousAt_const).sub continuousAt_const).eventually (lt_mem_nhds δ₂))
  let v := d⁻¹ • (b - a)
  apply (Measure.measure_pos_of_mem_nhds volume (x := a) ?_).ne' (small (f a) δ v)
  filter_upwards [op.mem_nhds ha, yt (op.mem_nhds hb), st, en] with x hx hy start last
  by_contra miss
  let z := (AffineMap.lineMap x (y x) : ℝ → ℂ)
  have mz := cv.mapsTo_lineMap hx hy
  have cz : Continuous z := by unfold z; fun_prop
  let g (t : ℝ) := dist (f (z t)) (f a) - d * t
  have cg (t) (ht : t ∈ Icc (0:ℝ) 1) : ContinuousAt g t :=
    (((cont.continuousAt (op.mem_nhds (mz ht))).comp cz.continuousAt).dist
      continuousAt_const).sub (continuousAt_const.mul continuousAt_id)
  have cl := (continuousOn_of_forall_continuousAt cg).preimage_isClosed_of_isClosed
    isClosed_Icc (isClosed_Iic (a := δ))
  rw [inter_comm] at cl
  apply (show δ < g 1 by simpa [g,z] using last).not_ge
  refine cl.Icc_subset_of_forall_mem_nhdsWithin (show g 0 ≤ δ by simpa [g,z] using start.le)
    ?_ (right_mem_Icc.mpr zero_le_one)
  rintro t ⟨ht,h⟩
  rcases (show g t ≤ δ from ht).lt_or_eq with hlt | he
  · exact nhdsWithin_le_nhds ((cg t (Ico_subset_Icc_self h)) (Iic_mem_nhds hlt))
  have hz : z t ∉ B := by
    intro mem
    apply miss
    refine ⟨z t,mem,?_⟩
    have eq : dist (f (z t)) (f a) - δ = t * d := by rw [← he]; unfold g; ring
    rw [slider, eq]
    unfold v
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ dpos.ne', mul_one]
    simp [z, AffineMap.lineMap_apply_module', y]
  have ev := (cz.tendsto t).eventually (lip _ (mz (Ico_subset_Icc_self h)) hz)
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds ev, self_mem_nhdsWithin] with s hs st
  have ht := sub_nonneg.mpr (le_of_lt (show t < s from st))
  have size : dist (z s) (z t) = (s - t) * dist b a := by
    simp only [z, AffineMap.lineMap_apply_module', y, add_sub_cancel_right]
    rw [dist_eq_norm_sub, add_sub_add_right_eq_sub, ← sub_smul, norm_smul, Real.norm_of_nonneg ht,
      dist_eq_norm_sub]
  change g s ≤ δ
  rw [← he]
  unfold g
  change dist (f (z s)) (f (z t)) ≤ _ * dist (z s) (z t) at hs
  rw [size] at hs
  linarith only [hs, dist_triangle (f (z s)) (f (z t)) (f a),
    mul_le_mul_of_nonneg_left d₁.le ht]

/-! ### Two face interiors -/

section

variable {p q : ℂ → S} {a b : Bool} {C : ℝ≥0}

abbrev landing (p q : ℂ → S) := patch ∩ p ⁻¹' (q '' interior patch)

namespace Sel

variable (hp : Sel p) (hq : Sel q) {z : ℂ}

lemma rotates : (hp.rotate hq).source = interior patch ∩ p ⁻¹' (q '' interior patch) := rfl

lemma landingEq (hz : z ∈ landing p q) :
    hp.rotate hq z ∈ interior patch ∧ q (hp.rotate hq z) = p z :=
  ⟨hq.gate.map_target hz.2, hq.gate.right_inv hz.2⟩

lemma rotate_eq : EqOn p (q ∘ hp.rotate hq) (hp.rotate hq).source :=
  fun _ hz => (hq.gate.right_inv hz.2).symm

lemma of_eq {w} (hw : w ∈ interior patch) (e : p z = q w) :
    hp.rotate hq z = w := (congrArg hq.gate.symm e).trans (hq.gate.left_inv hw)

lemma lands_iff {w} (hz : z ∈ interior patch) (hw : w ∈ interior patch) :
    p z = q w ↔ z ∈ (hp.rotate hq).source ∧ hp.rotate hq z = w :=
  ⟨fun e => ⟨⟨hz,w,hw,e.symm⟩, hp.of_eq hq hw e⟩, fun ⟨hz,e⟩ => e ▸ hp.rotate_eq hq hz⟩

lemma landingCont : ContinuousOn (hp.rotate hq) (landing p q) :=
  hq.gate.continuousOn_symm.comp (hp.continuous.mono inter_subset_left) (fun _ h => h.2)

end Sel

variable {hp : Sel p} {hq : Sel q}

lemma Turns.signed (t : Turns a b hp hq) {z} (hz : z ∈ (hp.rotate hq).source) :
    Signed (sgn a * sgn b) (hp.rotate hq) z :=
  ⟨t.smooth.contDiffAt ((hp.rotate hq).open_source.mem_nhds hz), t.pos z hz⟩

lemma turns_of (h : ∀ z ∈ (hp.rotate hq).source, Signed (sgn a * sgn b) (hp.rotate hq) z) :
    Turns a b hp hq :=
  ⟨fun z hz => (h z hz).smooth.contDiffWithinAt, fun z hz => (h z hz).pos⟩

lemma Turns.symm (t : Turns a b hp hq) : Turns b a hq hp := by
  refine turns_of fun z hz => ?_
  rw [mul_comm]
  exact Signed.symm (e := hp.rotate hq) hz (t.signed ((hp.rotate hq).map_target hz))

lemma Twist.symm (t : Twist C a b hp hq) : Twist C b a hq hp :=
  ⟨t.turns.symm, t.back, t.spans⟩

open Metric in
-- Up to source edge, as long as target in face interior.
lemma Twist.landingLip (t : Twist C a b hp hq) {z} (hz : z ∈ landing p q) :
    ∃ s ∈ 𝓝[landing p q] z, LipschitzOnWith C (hp.rotate hq) s := by
  have nb : landing p q ∈ 𝓝[patch] z :=
    inter_mem self_mem_nhdsWithin (hp.continuous z hz.1 (hq.gate.open_target.mem_nhds hz.2))
  obtain ⟨ε, εpos, hε⟩ := Metric.mem_nhdsWithin_iff.mp nb
  obtain ⟨r, rpos, lt⟩ := exists_between εpos
  have hr := (inter_subset_inter_left patch (closedBall_subset_ball lt)).trans hε
  let B := ball z r ∩ interior patch
  have cl : closure B ⊆ landing p q :=
    (closure_minimal (inter_subset_inter ball_subset_closedBall interior_subset)
      (isClosed_closedBall.inter isClosed_patch)).trans hr
  have sub : B ⊆ (hp.rotate hq).source :=
    fun _ hw => ⟨hw.2, (cl (subset_closure hw)).2⟩
  have cv := (convex_ball z r).inter convex_patch.interior
  have lip : LipschitzOnWith C (hp.rotate hq) B :=
    cv.lipschitzOnWith_of_nnnorm_fderiv_le (fun _ hw => (t.turns.signed (sub hw)).diff)
      (fun _ hw => t.spans _ (sub hw))
  refine ⟨closure B, ?_, lip.closure ((hp.landingCont hq).mono cl)⟩
  apply mem_of_superset _ isOpen_ball.inter_closure
  rw [closure_interior_patch]
  exact inter_mem (nhdsWithin_le_nhds (ball_mem_nhds _ rpos))
    (mem_of_superset self_mem_nhdsWithin inter_subset_left)

open Arcs.Surface.GeometryProof (harea_complex harea_lip image_le_of_local) in
lemma null_image (hp : Sel p) (hq : Sel q) {r : ℂ → ℂ}
    (lip : LocallyLipschitzOn (landing p q) (r ∘ hp.rotate hq)) :
    volume (r '' {w ∈ interior patch | q w ∈ p '' frontier patch}) = 0 := by
  let s := landing p q ∩ frontier patch
  have ms : MeasurableSet s := by
    refine MeasurableSet.inter ?_ isClosed_frontier.measurableSet
    -- no σ structure on S; use closed preimage
    have cl := hp.continuous.preimage_isClosed_of_isClosed isClosed_patch
      hq.gate.open_target.isClosed_compl
    have e : landing p q = patch \ (patch ∩ p ⁻¹' hq.gate.targetᶜ) := by
      change patch ∩ p ⁻¹' hq.gate.target = _
      rw [preimage_compl]
      grind
    rw [e]
    exact measurableSet_patch.diff cl.measurableSet
  have nv : volume s = 0 := measure_mono_null inter_subset_right null_frontier_patch
  suffices h : volume ((r ∘ hp.rotate hq) '' s) ≤ volume s by
    apply measure_mono_null _ (nonpos_iff_eq_zero.mp (h.trans_eq nv))
    rintro _ ⟨w, ⟨hw,z,hz,e⟩, rfl⟩
    exact ⟨z, ⟨⟨isClosed_patch.frontier_subset hz,w,hw,e.symm⟩, hz⟩,
      congrArg r (hp.of_eq hq hw e)⟩
  refine image_le_of_local ms ?_ Subset.rfl
  intro z hz
  obtain ⟨K,U,hU,hl⟩ := lip hz.1
  obtain ⟨V,o,v,m⟩ := mem_nhdsWithin.mp hU
  refine ⟨V, o.mem_nhds v, fun t ht _ => ?_⟩
  have vt := measure_mono_null (ht.trans inter_subset_left) nv
  have tu : t ⊆ U := fun _ hw => m ⟨(ht hw).2,(ht hw).1.1⟩
  have h := harea_lip K.coe_nonneg (hl.mono tu).dist_le_mul
  simpa only [harea_complex, vt, mul_zero] using h

variable {k f : ℂ → X}

-- Transfer to a germ whose values lie on the graph
omit [TopologicalSpace S] in
lemma link_germ (h : MetricVelocity.Links q p k f) {Y : Type} [TopologicalSpace Y] {D : Set Y}
    {α β : Y → ℂ} (ca : ContinuousOn α D) (cb : ContinuousOn β D)
    (m : ∀ z ∈ D, (α z, β z) ∈ locus patch q p) {z : Y} (hz : z ∈ D) :
    ∃ i : X ≃ᵢ X, k ∘ α =ᶠ[𝓝[D] z] i ∘ f ∘ β := by
  obtain ⟨i, ih⟩ := h _ (m z hz)
  exact ⟨i, (tendsto_nhdsWithin_iff.mpr
    ⟨(ca.prodMk cb z hz).tendsto, eventually_nhdsWithin_of_forall m⟩).eventually ih⟩

omit [TopologicalSpace S] in
lemma link_cont (h : MetricVelocity.Links q p k f) (cf : ContinuousOn f patch) :
    ContinuousOn (k ∘ Prod.fst) (locus patch q p) := by
  intro z hz
  obtain ⟨i, e⟩ := link_germ h continuous_fst.continuousOn continuous_snd.continuousOn
    (fun _ h => h) hz
  exact ((i.continuous.comp_continuousOn
    (cf.comp continuous_snd.continuousOn (fun _ h => h.1.2))) z hz).congr_of_eventuallyEq_of_mem
      e hz

-- On seam preimage in q coming from p-frontier, slider has null image
-- because upon precomposing with the transition p → q, it's locally
-- Lipschitz.
lemma Twist.small (t : Twist C a b hp hq) {L} (hf : LipschitzOnWith L f patch)
    (h : MetricVelocity.Links q p k f) (o δ v) :
    volume (slider k o δ v '' {w ∈ interior patch | q w ∈ p '' frontier patch}) = 0 := by
  apply null_image hp hq
  intro z hz
  obtain ⟨i,e⟩ := link_germ h (hp.landingCont hq) continuousOn_id (fun w hw =>
    ⟨⟨interior_subset (hp.landingEq hq hw).1, hw.1⟩, (hp.landingEq hq hw).2⟩) hz
  obtain ⟨U,hU,hu⟩ := t.landingLip hz
  let D := (U ∩ landing p q) ∩ {w | k (hp.rotate hq w) = i (f w)}
  have lip : LipschitzOnWith L (k ∘ hp.rotate hq) D := by
    refine LipschitzOnWith.of_dist_le_mul (fun x hx y hy => ?_)
    rw [Function.comp_apply, Function.comp_apply,
        show k _ = i (f x) from hx.2, show k _ = i (f y) from hy.2, i.dist_eq]
    exact hf.dist_le_mul _ hx.1.2.1 _ hy.1.2.1
  exact ⟨_, D, inter_mem (inter_mem hU self_mem_nhdsWithin) e,
    (hu.mono (show D ⊆ U from fun _ h => h.1.1)).sub
      ((ContinuousLinearMap.toSpanSingleton ℝ v).lipschitzWith.comp_lipschitzOnWith
        (((LipschitzWith.dist_left o).sub (LipschitzWith.const δ)).comp_lipschitzOnWith lip))⟩

lemma Twist.local_bound (t : Twist C a b hp hq) {L} (hf : LipschitzOnWith L f patch)
    (h : MetricVelocity.Links q p k f) {z} (hz : z ∈ (hq.rotate hp).source) :
    ∀ᶠ w in 𝓝 z, dist (k w) (k z) ≤ (L*C : ℝ≥0) * dist w z := by
  have nb := (hq.rotate hp).open_source.mem_nhds hz
  obtain ⟨i,e⟩ := link_germ h continuousOn_id (hq.rotate hp).continuousOn (fun w hw =>
    ⟨⟨interior_subset hw.1, interior_subset ((hq.rotate hp).map_source hw).1⟩,
      hq.rotate_eq hp hw⟩) hz
  have sub : (hq.rotate hp).source ⊆ landing q p := fun _ h => ⟨interior_subset h.1,h.2⟩
  obtain ⟨D,hD,ld⟩ := t.symm.landingLip (sub hz)
  rw [nhdsWithin_eq_nhds.mpr (mem_of_superset nb sub)] at hD
  rw [nhdsWithin_eq_nhds.mpr nb] at e
  simp only [Function.comp_id] at e
  filter_upwards [hD, nb, e] with w hw hw' ew
  rw [ew, e.eq_of_nhds]
  simp only [Function.comp_apply, i.dist_eq, NNReal.coe_mul, mul_assoc]
  refine (hf.dist_le_mul _ (interior_subset ((hq.rotate hp).map_source hw').1) _
    (interior_subset ((hq.rotate hp).map_source hz).1)).trans ?_
  exact mul_le_mul_of_nonneg_left (ld.dist_le_mul _ hw _ (mem_of_mem_nhds hD)) L.coe_nonneg

-- As for Plot.compact_locus.
lemma compact_locus [T2Space S] (hp : Sel p) (hq : Sel q) :
    IsCompact (locus patch p q) :=
  (isCompact_patch.prod isCompact_patch).of_isClosed_subset
    ((isClosed_patch.prod isClosed_patch).isClosed_eq
      (hp.continuous.comp continuous_fst.continuousOn (fun _ h => h.1))
      (hq.continuous.comp continuous_snd.continuousOn (fun _ h => h.2)))
    (fun _ h => h.1)

end

/-! ### BandTables-to-face transfer -/

section

variable [Finite ι] {p : ι → ℂ → S} {q : ℂ → S}
variable (hp : BandTables p) (hq : Sel q) {C : ℝ≥0} {n : ι → Bool} {b : Bool}
variable (t : ∀ i, Twist C (n i) b (hp.face i) hq)

include hp hq in
lemma link_continuous [T2Space S]
    {f : ι → ℂ → X} {L} (hf : FaceLip L f) {k : ℂ → X}
    (h : ∀ i, MetricVelocity.Links q (p i) k (f i)) : ContinuousOn k patch := by
  refine continuousOn_iff_isClosed.mpr fun F cl => ?_
  refine ⟨⋃ i, Prod.fst '' (locus patch q (p i) ∩ (k ∘ Prod.fst) ⁻¹' F),
    isClosed_iUnion_of_finite (fun i => ?_), ?_⟩
  · have hc := compact_locus hq (hp.face i)
    have cp := link_cont (h i) (hf i).continuousOn
    exact ((hc.of_isClosed_subset (cp.preimage_isClosed_of_isClosed hc.isClosed cl)
      inter_subset_left).image continuous_fst).isClosed
  · ext z
    simp only [mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨hz,hp'⟩
      obtain ⟨i,w,hw,e⟩ := hp.cover (q z)
      exact ⟨⟨i, (z,w), ⟨⟨⟨hp',hw⟩, e.symm⟩, hz⟩, rfl⟩, hp'⟩
    · rintro ⟨⟨i,zw,⟨_,h⟩,rfl⟩,hz⟩
      exact ⟨h,hz⟩

abbrev badSet (p : ι → ℂ → S) (q : ℂ → S) :=
  ⋃ i, {w ∈ interior patch | q w ∈ p i '' frontier patch}

omit [Finite ι] in
lemma hit {z} (hz : z ∈ interior patch) (hb : z ∉ badSet p q) :
    ∃ i, z ∈ (hq.rotate (hp.face i)).source := by
  obtain ⟨i,w,hw,e⟩ := hp.cover (q z)
  refine ⟨i, hz, w, ?_, e⟩
  exact of_not_not fun h => hb
    (mem_iUnion.mpr ⟨i, hz, w, ⟨subset_closure hw,h⟩,e⟩)

include t

lemma testLip [T2Space S] {f : ι → ℂ → X} {L} (hf : FaceLip L f)
    {k : ℂ → X} (h : ∀ i, MetricVelocity.Links q (p i) k (f i)) : LipschitzOnWith (L*C) k patch := by
  have cont := link_continuous hp hq hf h
  rw [← closure_interior_patch]
  refine LipschitzOnWith.closure (by rwa [closure_interior_patch])
    (removal isOpen_interior convex_patch.interior (cont.mono interior_subset) (badSet p q) ?_ ?_)
  · intro o δ v
    rw [badSet, image_iUnion]
    exact measure_iUnion_null fun i => (t i).small (hf i) (h i) o δ v
  · intro z hz hb
    obtain ⟨i, hi⟩ := hit hp hq hz hb
    exact (t i).local_bound (hf i) (h i) hi

lemma divides : Divides (fun i => (hq.rotate (hp.face i)).source) where
  sub i := fun _ h => h.1
  disjoint i j ne := disjoint_left.mpr fun _ hi hj =>
    disjoint_left.mp (hp.disjoint ne) hi.2 hj.2
  cover := by
    have ae : ∀ᵐ z, z ∉ badSet p q := by
      rw [ae_iff]
      simp only [not_not, ofPred_mem_eq]
      refine measure_iUnion_null fun i => ?_
      simpa only [image_id] using null_image (hp.face i) hq (r := id)
        (fun _ h => ⟨C,(t i).landingLip h⟩)
    rw [ae_restrict_iff' measurableSet_patch]
    filter_upwards [ae, interior_ae_patch] with z hz hi hw
    exact hit hp hq (hi.mpr hw) hz
end

-- Extracted from MetricVelocity.TransferProof to reuse here.
public lemma linksPlain {T : Type} (q p : ℂ → T) (f : T → X) :
    MetricVelocity.Links q p (f ∘ q) (f ∘ p) := by
  intro u _
  refine ⟨IsometryEquiv.refl _, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with v hv
  exact congrArg f hv.2

lemma length_le [T2Space S] [Finite ι] {p : ι → ℂ → S}
    (hp : BandTables p) {q : κ → ℂ → S} (hq : ∀ j, Sel (q j))
    {C} {n : ι → Bool} {m : κ → Bool} (h : ∀ i j, Twist C (n i) (m j) (hp.face i) (hq j))
    {x y d} (t : Trail q x y d) {r : ℝ} (hr : 0 < r) :
    tread p r x y ≤ C * d := by
  let F := tread p r x
  have li : FaceLip 1 (fun i => F ∘ p i) := by
    simpa [F] using faceLip_tread p hr.le x 1
  have lt : FaceLip (1*C) (fun j => F ∘ q j) :=
    fun j => testLip hp (hq j) (fun i => h i j) li (fun i => linksPlain _ _ F)
  rw [one_mul] at lt
  simpa only [F, tread_self p hr.le, dist_zero_left, Real.norm_eq_abs,
    abs_of_nonneg (tread_nonneg p hr.le _ _)] using lt.dist_le_trail t

/-! ### Obtaining the twists -/

section

variable {a b : Bool} {p q : ℂ → S}

lemma norm_bound {G H L : Op} (det : H.det ≠ 0) (B : ℝ≥0)
    (h : ∀ v, ‖H (L v)‖ ≤ B * ‖G v‖) :
    ‖L‖ ≤ ‖H.inverse‖ * ((B : ℝ) * ‖G‖) := by
  refine L.opNorm_le_bound (by positivity) fun v => ?_
  rw [mul_assoc, mul_assoc]
  have step := H.inverse.le_opNorm (H (L v))
  rw [(Op.isInvertible det).inverse_apply_self] at step
  refine step.trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  exact (h v).trans (mul_le_mul_of_nonneg_left (G.le_opNorm v) B.coe_nonneg)

abbrev Loc (p q : ℂ → S) := locus patch p q

omit [TopologicalSpace S] in
lemma fst_tendsto {z : ℂ × ℂ} : Tendsto Prod.fst (𝓝[Loc p q] z) (𝓝[patch] z.1) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    continuousAt_fst.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun _ h => h.1.1)

omit [TopologicalSpace S] in
lemma snd_tendsto {z : ℂ × ℂ} : Tendsto Prod.snd (𝓝[Loc p q] z) (𝓝[patch] z.2) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    continuousAt_snd.continuousWithinAt
    (eventually_nhdsWithin_of_forall fun _ h => h.1.2)

-- Local elliptic comparison ⇒ uniform derivative bound.
lemma spans [T2Space S] (hp : Sel p) (hq : Sel q)
    (h : ∀ z ∈ Loc p q, ∃ (G H : ℂ → Op) (B : ℝ≥0),
      ContinuousWithinAt G patch z.1 ∧ ContinuousWithinAt H patch z.2 ∧ (H z.2).det ≠ 0 ∧
      ∀ᶠ w in 𝓝[Loc p q] z, w.1 ∈ interior patch → w.2 ∈ interior patch → ∀ v,
        ‖H w.2 (fderiv ℝ (hp.rotate hq) w.1 v)‖ ≤ B * ‖G w.1 v‖) :
    ∀ᶠ C in atTop, Spans C hp hq := by
  let P (C : ℝ≥0) (w : ℂ × ℂ) :=
    w.1 ∈ interior patch → w.2 ∈ interior patch → ‖fderiv ℝ (hp.rotate hq) w.1‖ ≤ C
  have ev (z) (hz : z ∈ Loc p q) : ∃ C, ∀ᶠ w in 𝓝[Loc p q] z, P C w := by
    obtain ⟨G,H,B,g,i,d,r⟩ := h z hz
    have f := @fst_tendsto S p q z
    have s := @snd_tendsto S p q z
    have bound := (((Op.continuousAt_inverse d).comp_continuousWithinAt i).tendsto.comp s).norm.mul
      (tendsto_const_nhds (x := (B:ℝ)) |>.mul ((g.tendsto.comp f).norm))
    let R := ‖(H z.2).inverse‖ * (B * ‖G z.1‖) + 1
    refine ⟨R.toNNReal, ?_⟩
    filter_upwards [r,
      ((ContinuousLinearMap.continuous_det.tendsto _).comp (i.tendsto.comp s)).eventually_ne d,
      bound (Iio_mem_nhds (lt_add_one _))] with w r d b wx wy
    exact (norm_bound d B (r wx wy)).trans ((le_of_lt b).trans (Real.le_coe_toNNReal R))
  -- tube, as Plot.uniform
  have tube : ∀ᶠ x in atTop ×ˢ 𝓝ˢ (Loc p q), x.2 ∈ Loc p q → P x.1 x.2 := by
    apply (compact_locus hp hq).mem_prod_nhdsSet_of_forall
    intro z hz
    obtain ⟨C,hC⟩ := ev z hz
    rw [eventually_nhdsWithin_iff] at hC
    exact eventually_prod_iff.mpr ⟨_, eventually_ge_atTop C, _, hC,
      fun {_} d {_} g hz hx hy => (g hz hx hy).trans d⟩
  filter_upwards [tube.curry] with C hC x hx
  have y := ((hp.rotate hq).map_source hx).1
  have l : (x, hp.rotate hq x) ∈ Loc p q :=
    ⟨⟨interior_subset hx.1, interior_subset y⟩, hp.rotate_eq hq hx⟩
  exact hC.self_of_nhdsSet _ l l hx.1 y

variable {hp : Sel p} {hq : Sel q}

def Grams (hp : Sel p) (hq : Sel q) (G H : ℂ → Op) : Prop :=
  ∀ z ∈ (hp.rotate hq).source, ∀ v,
    ‖G z v‖ ^ 2 = ‖H (hp.rotate hq z) (fderiv ℝ (hp.rotate hq) z v)‖ ^ 2

variable {G H : ℂ → Op}
lemma Grams.symm (h : Grams hp hq G H) (t : Turns a b hp hq) :
    Grams hq hp H G := by
  intro z hz v
  let e := hp.rotate hq
  change ‖H z v‖ ^ 2 = ‖G (e.symm z) (fderiv ℝ e.symm z v)‖ ^ 2
  have m := e.map_target hz
  have c := ((t.signed m).diff.hasFDerivAt.comp z (t.symm.signed hz).diff.hasFDerivAt)
  have d := (c.congr_of_eventuallyEq (show id =ᶠ[𝓝 z] e ∘ e.symm from
    EventuallyEq.symm (e.eventually_right_inverse hz))).unique (hasFDerivAt_id _)
  have dv : fderiv ℝ e (e.symm z) (fderiv ℝ e.symm z v) = v := DFunLike.congr_fun d v
  rw [h _ m, e.right_inv hz, dv]

lemma Grams.uniform [T2Space S] (h : Grams hp hq G H)
    (cg : ContinuousOn G patch) (ch : ContinuousOn H patch)
    (det : ∀ z ∈ patch, 0 < (H z).det) : ∀ᶠ C in atTop, Spans C hp hq := by
  apply spans
  intro z hz
  refine ⟨G,H,1,cg _ hz.1.1, ch _ hz.1.2, (det _ hz.1.2).ne', ?_⟩
  filter_upwards [self_mem_nhdsWithin] with w hw wx wy v
  obtain ⟨s,e⟩ := (hp.lands_iff hq wx wy).mp hw.2
  rw [NNReal.coe_one, one_mul, ← e]
  exact ge_of_eq ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (h _ s v))

variable {g h : S → S → ℂ} {U : Set S}

lemma modelSigned (l : Plot g a p) {z} (hz : z ∈ interior patch) :
    Signed (sgn a) (g (p z) ∘ p) z := by
  obtain ⟨f,e,s⟩ := l.probe.model z (interior_subset hz)
  rw [nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp hz)] at e
  exact s.congr e

lemma modelOp (l : Plot g a p) {z} (hz : z ∈ patch) :
    ∃ F : ℂ → Op, ContinuousWithinAt F patch z ∧ (F z).det ≠ 0 ∧
      ∀ᶠ w in 𝓝[patch] z, w ∈ interior patch → HasFDerivAt (g (p z) ∘ p) (F w) w := by
  obtain ⟨f,e,s⟩ := l.probe.model z hz
  have c := s.smooth.of_le (show 1 ≤ (∞ : ℕ∞ω) by simp)
  refine ⟨_, (c.continuousAt_fderiv (by simp)).continuousWithinAt, s.regular, ?_⟩
  rw [EventuallyEq, eventually_nhdsWithin_iff] at e
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds e.eventually_nhds,
    eventually_nhdsWithin_of_eventually_nhds (c.eventually (by simp))] with w e d hw
  refine (d.differentiableAt (by simp)).hasFDerivAt.congr_of_eventuallyEq ?_
  filter_upwards [e, mem_interior_iff_mem_nhds.mp hw] using fun _ e h => e h

lemma Signed.cancel {s t : ℝ} {E F : ℂ → ℂ} {z} (c : ContinuousAt E z)
    (f : Signed t F (E z)) (h : Signed s (F ∘ E) z) :
    Signed (s*t) E z := by
  obtain ⟨e,rfl,m⟩ := f.chart
  have i : Signed t e.symm ((e ∘ E) z) := Signed.symm (e.map_source m)
    (by rwa [Function.comp_apply, e.left_inv m])
  exact (i.comp h).congr (EventuallyEq.symm (c.eventually (e.eventually_left_inverse m)))

lemma square {x : S} {z : ℂ} (hz : z ∈ (hp.rotate hq).source) {f : ℂ → ℂ}
    (e : h x =ᶠ[𝓝 (p z)] f ∘ g x) :
    (h x ∘ q) ∘ hp.rotate hq =ᶠ[𝓝 z] f ∘ (g x ∘ p) := by
  filter_upwards [(hp.rotate hq).open_source.mem_nhds hz, (hp.gate.continuousAt hz.1).eventually e]
    with w m eg
  exact (congrArg (h x) (hp.rotate_eq hq m).symm).trans eg

lemma Rechart.turns (r : Rechart U g h) (l : Plot g a p) (m : Plot h b q)
    (core : MapsTo p (interior patch) U) :
    Turns a b (plotSel l) (plotSel m) := by
  refine turns_of fun z hz => ?_
  let E := (plotSel l).rotate (plotSel m)
  obtain ⟨_,tr⟩ := r (p z)
  obtain ⟨f,e,s,d,-⟩ := tr.self_of_nhds (core hz.1)
  have sf : Signed 1 f ((g (p z) ∘ p) z) := ⟨s,by rwa [one_mul]⟩
  have sm := modelSigned m (E.map_source hz).1
  have qz : p z = q (E z) := (plotSel l).rotate_eq (plotSel m) hz
  rw [← qz] at sm
  apply Signed.cancel (E.continuousAt hz) sm
  have G := sf.comp (modelSigned l hz.1)
  rw [mul_one] at G
  exact G.congr (square hz e)

lemma Rechart.bounds [T2Space S] (r : Rechart U g h) (l : Plot g a p) (m : Plot h b q)
    (t : Turns a b (plotSel l) (plotSel m))
    (core : ∀ z ∈ ((plotSel l).rotate (plotSel m)).source, p z ∈ U) :
    ∀ᶠ C in atTop, Spans C (plotSel l) (plotSel m) := by
  apply spans
  intro z hz
  obtain ⟨G,cg,-,dg⟩ := modelOp l hz.1.1
  obtain ⟨H,ch,d,dh⟩ := modelOp m hz.1.2
  obtain ⟨B,tr⟩ := r (p z.1)
  refine ⟨G,H,B.toNNReal,cg,ch,d,?_⟩
  filter_upwards [fst_tendsto.eventually dg, snd_tendsto.eventually dh,
    ((l.continuous _ hz.1.1).tendsto.comp fst_tendsto).eventually tr, self_mem_nhdsWithin]
    with ⟨x,y⟩ gx hy tr hw hx hy' v
  obtain ⟨memb,e⟩ := ((plotSel l).lands_iff (plotSel m) hx hy').mp hw.2
  simp only [Function.comp_apply] at e gx hy tr memb ⊢
  subst y
  obtain ⟨f,eq,s,-,b⟩ := tr (core x memb)
  rw [← hz.2] at hy
  have c := (((hy hy').comp x (t.signed memb).diff.hasFDerivAt).congr_of_eventuallyEq
    (square memb eq).symm).unique ((s.differentiableAt (by simp)).hasFDerivAt.comp x (gx hx))
  exact (congrArg norm (DFunLike.congr_fun c v)).trans_le
    (ContinuousLinearMap.le_of_opNorm_le _ (b.trans (Real.le_coe_toNNReal _)) _)

end

lemma info [T2Space S] : StretchInfo.{u} S where
  rotate hp hq := ⟨hp.rotates hq, rfl, fun _ hz _ hw => hp.lands_iff hq hz hw⟩
  rotate_eq := Sel.rotate_eq
  symm := Twist.symm
  canvas hp := ⟨fun i => plotSel (hp.plot i), hp.disjoint, hp.cover⟩
  presents hp := by
    refine ⟨fun i => ⟨hp.continuous i, (hp.chart i).isOpenEmbedding_restrict⟩,
      fun i j ne => disjoint_left.mpr ?_, hp.surj⟩
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
    exact ne (hp.eq_of_mem_interior hx (interior_subset hy) e.symm).1
  move F p _ _ hp := by
    refine ⟨fun i => ⟨F.continuous.comp_continuousOn (hp.plot i).continuous,
      F.isOpenEmbedding.comp (hp.plot i).interior, fun z hz => ?_⟩,
      fun i j ne => disjoint_left.mpr ?_, fun x => ?_⟩
    · simpa [Function.comp_def] using (hp.plot i).model z hz
    · rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,e⟩
      exact disjoint_left.mp (hp.disjoint ne) ⟨x,hx,rfl⟩ ⟨y,hy,F.injective e⟩
    · obtain ⟨i,z,hz,e⟩ := hp.cover (F.symm x)
      exact ⟨i,z,hz,F.eq_symm_apply.mp e⟩
  test hp _ hq _ _ _ t :=
    ⟨divides hp hq t, fun hf _ h => testLip hp hq t hf h⟩
  diff hp hq _ _ _ t :=
    ⟨⟨_,
      fun i => divides hq (hp.face i) (fun j => (t i j).symm),
      fun j => divides hp (hq.face j) (fun i => t i j),
      fun i j => (t i j).turns.smooth,
      fun i j _ hz => ((t i j).turns.signed hz).regular⟩,
      fun i j => (t i j).turns.pos, fun i j => (hp.face i).rotate_eq (hq.face j), fun _ _ => rfl⟩
  length := length_le
  metric hp hq _ _ t _ _ hg hh eq := by
    apply (Filter.Eventually.exists (f := atTop))
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have h := Grams.symm (eq i j) (t i j)
    have cg := (hg.contDiff i).continuousOn
    have ch := (hh.contDiff j).continuousOn
    filter_upwards [Grams.uniform (eq i j) cg ch (hh.pos j),
      h.uniform ch cg (hg.pos i)] with C a b using ⟨t i j,a,b⟩
  same U g x :=
    ⟨1, .of_forall fun y _ => ⟨id, .rfl, contDiffAt_id,
      by rw [fderiv_id]; change 0 < (1 : Op).det; rw [Op.det_one]; exact zero_lt_one,
      by simp⟩⟩
  rechart r s _ _ hp hq core := by
    apply (Filter.Eventually.exists (f := atTop))
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have t := r.turns (hp i) (hq j) (core i)
    filter_upwards [r.bounds (hp i) (hq j) t (fun _ hz => core i hz.1),
      s.bounds (hq j) (hp i) t.symm (fun _ hz => by
        obtain ⟨z,hz,e⟩ := hz.2
        exact Set.mem_of_eq_of_mem e.symm (core i hz))] with C a b using ⟨t,a,b⟩

public theorem Stretches.of_prerequisites : Stretches.{u} where
  info _ := Triangulation.info

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
