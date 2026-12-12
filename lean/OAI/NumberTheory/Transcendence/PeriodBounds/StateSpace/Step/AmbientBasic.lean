module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.AmbientSpace
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.AmbientUnion
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop

/-!
# Ambient pad

Some code and ideas for UL limits after Schanuel.Microstates.Ultralimit,
StateSpace.Disk (notices apply). Here in particular the canonical restrictions
and model of ordinary direct-limit completion.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Basic

open Classical DigitBand
variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι] {B C : DigitBand ι}

omit [Digit] in
lemma large (B : DigitBand ι) : ∀ᶠ n in filt, B ≤ radial n :=
  B.eventually_radial.filter_mono filt_le

def stretch (t : Therm) (n : ℕ) (x : A (Labels B)) : A (box ι n) :=
  if h : B ≤ radial n then grow t h x else zeroSeries A t ι n

lemma stretch_eq (t : Therm) {n : ℕ} (h : B ≤ radial n) (x : A (Labels B)) :
    stretch t n x = grow t h x := dite_eq_left h

variable [A.FlagInterpolation] [A.Fold] [DigitBand.CropFacts]

lemma wMap_stretch (t : Therm) (n : ℕ) : WMap (stretch (A := A) (B := B) t n) := by
  unfold stretch
  split
  · exact wMap_grow ..
  · exact ⟨continuous_const, fun a b h => ((congrArg wCenter
      (show ContinuousMap.const _ _ = b from ContinuousMap.ext h)).symm.trans
        (wCenter_const _)).symm⟩

lemma holds_stretch (t : Therm) (x : A (Labels B)) :
    Holds (fun n => stretch t n x) (embed t x) := by
  obtain ⟨m,hm⟩ := (large B).exists
  refine holds_form ⟨dist (grow t hm x) (zeroSeries A t ι m),
    (large (radial m : DigitBand ι)).mono fun n hn => ?_⟩
  have e := grow_steps hn t (A := A) (fun _ => 0)
    (fun _ => neg_nonpos.mpr (by positivity)) (fun _ => by change 0 ≤ (m:ℤ); positivity)
  beta_reduce
  rw [stretch_eq t (hm.trans hn)]
  unfold zeroSeries DigitBand.step
  rw [← grow_grow t hm hn, ← e, (isometry_grow t hn).dist_eq]

lemma isometry_embed (B : DigitBand ι) : Isometry (embed (A := A) (B := B) t) := by
  exact Isometry.of_dist_eq fun x y =>
    tendsto_nhds_unique ((holds_stretch t x).dist (holds_stretch t y))
      (tendsto_const_nhds.congr' ((large B).mono fun _ h => by
        beta_reduce
        rw [stretch_eq t h, stretch_eq t h, (isometry_grow t h).dist_eq]))

lemma embed_grow {B C : DigitBand ι} (h : C ≤ B) (x : A (Labels C)) :
    embed t (DigitBand.grow t h x) = embed t x := by
  exact ((holds_stretch _ _).congr ((large B).mono fun n k => by
    rw [stretch_eq t k, grow_grow, stretch_eq t (h.trans k)])).unique (holds_stretch t x)

lemma wMap_embed (B : DigitBand ι) : WMap (embed (A := A) (B := B) t) := by
  refine ⟨(isometry_embed B).continuous, fun a b hab => ?_⟩
  let v (n) : C(Circle, A (box ι n)) :=
    ⟨_, (wMap_stretch t n).continuous.comp a.continuous⟩
  let b' : C(Circle, rawBackdrop A t ι) := b
  have h : UL.LimC (fun n => v n) b' := by
    intro s z ht
    change Holds (fun n => stretch t n (a (s n))) (b z)
    rw [← hab]
    apply (holds_stretch _ _).congr_dist
    have h := tendsto_const_nhds (x := a z) |>.dist ((a.continuous.tendsto z).comp ht)
    rw [dist_self] at h
    exact h.congr' ((large B).mono fun _ h => by
      simp only [Function.comp_apply, stretch_eq t h, (isometry_grow t h).dist_eq])
  exact ((holds_stretch _ _).congr
    (.of_forall fun n => (wMap_stretch t n).map a (v n) (fun _ => rfl))).unique h.wCenter

omit [A.FlagInterpolation] [A.Fold] [DigitBand.CropFacts] in
lemma embed_lives {B : DigitBand ι} (x : A (Labels B)) : (embed t x).Lives := by
  exact subset_closure (Set.mem_iUnion.mpr ⟨_, x, rfl⟩)

lemma body_stage (B : DigitBand ι) : StateHull (stage A t B) := by
  exact StateHull.range (isometry_embed _) (wMap_embed _)

lemma stage_mono : Monotone (stage A t (ι := ι)) := by
  rintro B C h _ ⟨x,rfl⟩
  exact ⟨_, embed_grow h x⟩

lemma body_ambient : StateHull (ambient A t ι) := by
  exact StateHull.closeUnion stage_mono.directed_le (fun i _ => body_stage i)
    ((body_stage (radial 0)).nonempty.mono (Set.subset_iUnion _ _))

variable {x : AmbientSpace A t ι}

def cutRep (B : DigitBand ι) (x : AmbientSpace A t ι) (n : ℕ) : A (Labels B) :=
  if h : B ≤ radial n then crop h (x.rep n) else B.step A t 0

lemma near_cutRep (k : C ≤ B) (y : A (Labels B)) {ε : ℝ}
    (d : dist x (embed t y) < ε) :
    ∀ᶠ n in filt, dist (cutRep C x n) (crop k y) < ε := by
  filter_upwards [large B, ((holds_rep x).dist (holds_stretch t y)).eventually_lt_const d]
    with n h hn
  rw [stretch_eq t h] at hn
  rw [cutRep, dite_eq_left (k.trans h), ← crop_grow t k h]
  exact (dist_crop _ _ _).trans_lt hn

lemma restrict_le_embed {B C : DigitBand ι} (h : C ≤ B) (x : A (Labels B)) :
    (embed t x).restrict C = DigitBand.crop h x := by
  exact (Metric.tendsto_nhds.mpr fun ε he =>
    near_cutRep (x := embed t x) h x (by simpa using he)).limUnder_eq

lemma restrict_embed {B : DigitBand ι} (x : A (Labels B)) : (embed t x).restrict B = x := by
  rw [restrict_le_embed le_rfl, crop_self]

lemma restrict_ge_embed {B C : DigitBand ι} (h : C ≤ B) (x : A (Labels C)) :
    (embed t x).restrict B = DigitBand.grow t h x := by
  rw [← embed_grow h x, restrict_embed]

lemma approx_ge (C : DigitBand ι) (hx : x.Lives) {ε : ℝ} (he : 0 < ε) :
    ∃ (B : DigitBand ι) (_ : C ≤ B) (y : A (Labels B)), dist x (embed t y) < ε := by
  obtain ⟨z,hz,d⟩ := Metric.mem_closure_iff.mp hx _ he
  obtain ⟨B,hz⟩ := Set.mem_iUnion.mp hz
  obtain ⟨y,rfl⟩ := stage_mono (le_sup_left (b := C)) hz
  exact ⟨_, le_sup_right, y, d⟩

lemma tendsto_cutRep (C : DigitBand ι) (hx : x.Lives) :
    Tendsto (cutRep C x) filt (𝓝 (x.restrict C)) := by
  suffices h : Cauchy (map (cutRep C x) filt) from h.le_nhds_lim
  refine Metric.cauchy_iff.mpr ⟨inferInstance, fun ε he => ?_⟩
  obtain ⟨B,k,y,d⟩ := approx_ge C hx (half_pos he)
  refine ⟨{z | dist z (crop k y) < ε/2}, near_cutRep k y d, fun a ha b hb => ?_⟩
  exact (dist_triangle_right _ _ _).trans_lt
    ((add_lt_add ha hb).trans_eq (add_halves _))

lemma dist_restrict (B : DigitBand ι) {x y : AmbientSpace A t ι} (hx : x.Lives) (hy : y.Lives) :
    dist (x.restrict B) (y.restrict B) ≤ dist x y := by
  refine le_of_tendsto_of_tendsto ((tendsto_cutRep B hx).dist (tendsto_cutRep B hy))
    ((holds_rep x).dist (holds_rep y)) ?_
  filter_upwards [large B] with n hn
  rw [cutRep, cutRep, dite_eq_left hn, dite_eq_left hn]
  exact dist_crop ..

lemma uniform_restrict {S : Set (AmbientSpace A t ι)} (hs : IsCompact S) (hl : S ⊆ ambient A t ι) :
    TendstoUniformlyOn (fun B x => embed t (x.restrict B)) id atTop S := by
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_
  obtain ⟨B,h⟩ := StateHull.compact_approx stage_mono.directed_le hs hl
    (show 0 < ε/3 by positivity)
  filter_upwards [eventually_ge_atTop B] with C k x hx
  obtain ⟨z,hz,d⟩ := h x hx
  obtain ⟨y,rfl⟩ := stage_mono k hz
  have g := dist_restrict C (hl hx) (embed_lives y)
  rw [restrict_embed] at g
  apply (dist_triangle_right x _ (embed t y)).trans_lt
  rw [(isometry_embed _).dist_eq]
  linarith

lemma tendsto_restrict {x : AmbientSpace A t ι} (hx : x.Lives) :
    Tendsto (fun B => embed t (x.restrict B)) atTop (𝓝 x) := by
  exact (uniform_restrict isCompact_singleton (Set.singleton_subset_iff.mpr hx)).tendsto_at rfl

lemma lim_rho {x : AmbientSpace A t ι} (hx : x.Lives) :
    UL.Lim (fun n => x.rho n) x.raw := by
  apply (holds_rep x).ul.congr_dist
  refine tendsto_order.mpr ⟨fun _ h => .of_forall fun _ => h.trans_le dist_nonneg, fun ε he => ?_⟩
  obtain ⟨B,_,y,d⟩ := approx_ge (radial 0) hx (half_pos he)
  filter_upwards [large B, ((holds_rep x).dist (holds_stretch t y)).eventually_lt_const d]
    with n k g
  have d' := (dist_restrict (radial n) hx (embed_lives y)).trans_lt d
  rw [restrict_ge_embed k] at d'
  rw [stretch_eq t k] at g
  exact (dist_triangle_right _ _ _).trans_lt ((add_lt_add g d').trans_eq (add_halves ε))

end Basic

theorem AmbientLaw.of_prerequisites [DigitBand.CropFacts] : AmbientLaw where
  isometry_embed := Basic.isometry_embed
  wMap_embed := Basic.wMap_embed
  embed_grow := Basic.embed_grow
  embed_lives := Basic.embed_lives
  body_ambient := Basic.body_ambient
  body_stage := Basic.body_stage
  stage_mono := fun h => Basic.stage_mono h
  restrict_embed := Basic.restrict_embed
  restrict_le_embed := Basic.restrict_le_embed
  restrict_ge_embed := Basic.restrict_ge_embed
  dist_restrict := Basic.dist_restrict
  tendsto_restrict := Basic.tendsto_restrict
  uniform_restrict := Basic.uniform_restrict
  lim_rho := Basic.lim_rho

end OAI.NumberTheory.Transcendence.PeriodBounds.AmbientSpace
