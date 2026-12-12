module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Defect
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.DefectExtra
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.DefectFinite
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Close
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Core
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.CoreBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Comparator
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Center

/-!
# Limits — pad defect
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Debt

variable [Arena.Facts]
variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

open scoped ENNReal
open MeasureTheory
open AmbientSpace (embed embed_lives restrict_lim restrict_le_embed)

variable {s : ℝ}

omit [A.FlagInterpolation] [A.Fold] [Finite ι] in
lemma crop {B C : DigitBand ι} (hs : 0 ≤ s)
    (h : C ≤ B) {x y : A (Labels B)} (hx : Arena.Caps t.l t.u x) (hy : Arena.Caps t.l t.u y) :
    ef s (DigitBand.crop h x) (DigitBand.crop h y) ≤ ef s x y := by
  have g := (B.cut C.lo).good
  exact (le_self_add.trans (grade hs (DigitBand.finish h).good (hx.gradeK g) (hy.gradeK g))).trans
    (le_add_self.trans (grade hs g hx hy))

omit [Arena.Facts] [A.FlagInterpolation] [A.Fold] in
lemma D_restrict_le (s : ℝ) (x y : StateSpace A t ι) (B : DigitBand ι) :
    ENNReal.ofReal (Arena.D (A.shift (x.restrict B) (-s)) (y.restrict B)) ≤ x.Ds s y := by
  exact le_iSup (fun B => ef s (x.restrict B) (y.restrict B)) B

variable [AmbientSpace.AmbientFacts] [CoreFacts]

-- Combining also Rep/Limits.
lemma lower_joint (hs : 0 ≤ s) {α : Type} {l : Filter α}
    {B : α → DigitBand ι} (b : Tendsto B l atTop)
    {u v : ∀ i, A (Labels (B i))} {x y : StateSpace A t ι}
    (hu : Tendsto (fun i => embed t (u i)) l (𝓝 x.val))
    (hv : Tendsto (fun i => embed t (v i)) l (𝓝 y.val))
    (cu : ∀ᶠ i in l, ∃ a c : ℝ, Arena.Caps a c (u i))
    (cv : ∀ᶠ i in l, ∃ a c : ℝ, Arena.Caps a c (v i)) :
    x.Ds s y ≤ liminf (fun i => ef s (u i) (v i)) l := by
  rcases l.eq_or_neBot with rfl | hl
  · simp
  refine iSup_le fun C => ?_
  have h := (ENNReal.continuous_ofReal.comp (continuous s)).continuousAt.tendsto.comp
    ((restrict_lim C (lives x) hu (.of_forall fun _ => embed_lives _)).prodMk_nhds
      (restrict_lim C (lives y) hv (.of_forall fun _ => embed_lives _)))
  refine h.liminf_eq.symm.trans_le (liminf_le_liminf ?_)
  filter_upwards [tendsto_atTop.mp b C, cu, cv] with i p hi hj
  dsimp only [Function.comp]
  rw [restrict_le_embed p, restrict_le_embed p]
  obtain ⟨a,c,k⟩ := hi
  obtain ⟨d,f,m⟩ := hj
  let t' : Therm := ⟨min a d,max c f,(min_le_left ..).trans (k.ordered.trans (le_max_left ..))⟩
  exact crop (t := t') hs p (k.mono (min_le_left ..) (le_max_left ..))
    (m.mono (min_le_right ..) (le_max_right ..))

lemma lower (hs : 0 ≤ s) {α : Type} {l : Filter α}
    {B : α → DigitBand ι} (b : Tendsto B l atTop)
    {u v : ∀ i, A (Labels (B i))} {x y : StateSpace A t ι}
    (hu : Tendsto (fun i => embed t (u i)) l (𝓝 x.val))
    (hv : Tendsto (fun i => embed t (v i)) l (𝓝 y.val))
    (cu : ∀ᶠ i in l, Arena.Caps t.l t.u (u i))
    (cv : ∀ᶠ i in l, Arena.Caps t.l t.u (v i)) :
    x.Ds s y ≤ liminf (fun i => ef s (u i) (v i)) l := by
  exact lower_joint hs b hu hv (cu.mono fun _ h => ⟨_,_,h⟩) (cv.mono fun _ h => ⟨_,_,h⟩)

lemma tendsto_D_restrict {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) :
    Tendsto (fun B => ENNReal.ofReal (Arena.D (A.shift (x.restrict B) (-s)) (y.restrict B)))
      atTop (𝓝 (x.Ds s y)) := by
  exact tendsto_of_le_liminf_of_limsup_le
    (lower hs tendsto_id (tendsto_restrict x) (tendsto_restrict y)
      (.of_forall fun _ => caps_restrict ..) (.of_forall fun _ => caps_restrict ..))
    (limsup_le_of_le (h := .of_forall (D_restrict_le s x y)))

lemma tendsto_D_rho {s : ℝ} (hs : 0 ≤ s) (x y : StateSpace A t ι) :
    Tendsto (fun n => ENNReal.ofReal (Arena.D (A.shift (x.rho n) (-s)) (y.rho n)))
      atTop (𝓝 (x.Ds s y)) := by
  exact (tendsto_D_restrict hs x y).comp tendsto_radial

section
omit [AmbientSpace.AmbientFacts]

lemma lowerSemicontinuous_Ds (s : ℝ) :
    LowerSemicontinuous (fun p : StateSpace A t ι × StateSpace A t ι => p.1.Ds s p.2) := by
  exact lowerSemicontinuous_iSup fun B =>
    ((ENNReal.continuous_ofReal.comp (continuous s)).comp
      ((lipschitz_restrict B).continuous.prodMap
        (lipschitz_restrict B).continuous)).lowerSemicontinuous

lemma Ds_zero {s : ℝ} (hs : t.width ≤ s) (x y : StateSpace A t ι) :
    x.Ds s y = 0 := by
  refine le_zero_iff.mp (iSup_le fun B => ?_)
  change ENNReal.ofReal (f _ _ _) ≤ _
  rw [vanishes hs (caps_restrict ..) (caps_restrict ..), ENNReal.ofReal_zero]

lemma Ds_anti {r s : ℝ} (_hr : 0 ≤ r) (h : r ≤ s) (x y : StateSpace A t ι) :
    x.Ds s y ≤ x.Ds r y := by
  exact iSup_mono fun B => ENNReal.ofReal_le_ofReal
    (finite_antitone (caps_restrict ..) (caps_restrict ..) h)

omit [CoreFacts] [A.FlagInterpolation] [A.Fold]

lemma Ds_triangle {r s : ℝ} (_hr : 0 ≤ r) (_hs : 0 ≤ s)
      (x y z : StateSpace A t ι) :
    x.Ds (r+s) z ≤ x.Ds r y + y.Ds s z := by
  exact iSup_le fun B => (triangle _ _ _ (y.restrict B) _).trans
    (add_le_add (D_restrict_le ..) (D_restrict_le ..))

end

lemma Ds_chord {s : ℝ} (hs : 0 ≤ s)
      (x x' y y' : StateSpace A t ι) (z : I) :
    (chord x x' z).Ds s (chord y y' z) ≤
      ENNReal.ofReal (1-z) * x.Ds s y + ENNReal.ofReal z * x'.Ds s y' := by
  have h (u v : StateSpace A t ι) :
      Tendsto (fun B => embed t (chord (u.restrict B) (v.restrict B) z))
        atTop (𝓝 (chord u v z).val) := by
    simp_rw [(AmbientSpace.isometry_embed _).map_chord, isometry_val.map_chord]
    have e : Continuous (fun p : (AmbientSpace A t ι × AmbientSpace A t ι) => chord p.1 p.2 z) :=
      continuous_chord continuous_fst continuous_snd continuous_const
    have t' := (e.tendsto (u.val, v.val)).comp
      ((tendsto_restrict u).prodMk_nhds (tendsto_restrict v))
    exact t'
  refine (lower hs tendsto_id (h x x') (h y y')
    (.of_forall fun _ => (caps_restrict ..).chord (caps_restrict ..) _)
    (.of_forall fun _ => (caps_restrict ..).chord (caps_restrict ..) _)).trans
      (liminf_le_of_frequently_le (.of_forall fun B => ?_))
  exact (convex ..).trans (add_le_add
    (mul_le_mul_right (D_restrict_le ..) _) (mul_le_mul_right (D_restrict_le ..) _))

omit [A.FlagInterpolation] [A.Fold] [AmbientSpace.AmbientFacts] [CoreFacts] in
lemma center {X : Type} [AddCommGroup X] (s : ℝ) (x y : C(Circle,A X)) :
    ef s (wCenter x) (wCenter y) ≤ ∫⁻ z, ef s (x z) (y z) ∂circleMeasure := by
  have h := (continuous s).comp (x.continuous.prodMk y.continuous)
  have i : Integrable (fun z => f s (x z) (y z)) circleMeasure :=
    loop_integrable h
  rw [ef, ← ofReal_integral_eq_lintegral_ofReal i (.of_forall fun _ => pos ..)]
  apply ENNReal.ofReal_le_ofReal
  let u : C(Circle,A X) := ⟨_,(A.isometry_shift (-s)).continuous.comp x.continuous⟩
  rw [f, (A.wMap_shift _).map x u (fun _ => rfl)]
  exact Arena.defect_wCenter id y u

lemma Ds_wCenter {s : ℝ} (hs : 0 ≤ s)
      (x y : C(Circle,StateSpace A t ι)) :
    (wCenter x).Ds s (wCenter y) ≤ ∫⁻ z, (x z).Ds s (y z) ∂circleMeasure := by
  let r B (u : C(Circle,StateSpace A t ι)) : C(Circle,A (Labels B)) :=
    ⟨_,(lipschitz_restrict B).continuous.comp u.continuous⟩
  have h u : Tendsto (fun B => embed t (wCenter (r B u))) atTop (𝓝 (wCenter u).val) := by
    let p : C(Circle,AmbientSpace A t ι) := ⟨_,isometry_val.continuous.comp u.continuous⟩
    let q B : C(Circle,AmbientSpace A t ι) :=
      ⟨_,(AmbientSpace.isometry_embed _).continuous.comp (r B u).continuous⟩
    have tq : Tendsto q atTop (𝓝 p) := by
      rw [ContinuousMap.tendsto_iff_tendstoUniformly, ← tendstoUniformlyOn_univ]
      have g := (AmbientSpace.uniform_restrict (isCompact_range p.continuous)
        (Set.range_subset_iff.mpr fun z => lives (u z))).comp p
      rw [Set.preimage_range] at g
      exact g
    rw [wMap_val.map u p (fun _ => rfl)]
    exact ((continuous_wCenter.tendsto p).comp tq).congr fun B =>
      ((AmbientSpace.wMap_embed B).map (r B u) (q B) (fun _ => rfl)).symm
  have c B u := Arena.caps_wCenter (r B u) (fun z => caps_restrict B (u z))
  exact (lower hs tendsto_id (h x) (h y) (.of_forall fun _ => c ..) (.of_forall fun _ => c ..)).trans
    (liminf_le_of_frequently_le (.of_forall fun B => (center s (r B x) (r B y)).trans
      (lintegral_mono fun z => D_restrict_le ..)))

variable [CoreBoundFacts] [ComparatorRateLaw]

omit [AmbientSpace.AmbientFacts] in
lemma lengths {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    let d := fun n => f 0 (x.rho n) (y.rho n)
    Tendsto d atTop (𝓝 (x.length - (x.lowOut y).length)) ∧
    Tendsto d atTop (𝓝 ((x.highOut y).length - y.length)) := by
  obtain ⟨a,c,k⟩ := (hx.eventually.and hy.eventually).exists
  obtain ⟨b,r⟩ := out_rate (ι := ι) t.width a
  obtain ⟨lo,hi,h⟩ := r le_rfl c k
  have hlo := CoreBoundFacts.length_of_reps lo.localized
    (fun n => Arena.lowOut (x.rho n) (y.rho n)) b
      ((b.ready_eventually _).mono fun _ hn => (h hn le_rfl).1)
  have hhi := CoreBoundFacts.length_of_reps hi.localized
    (fun n => Arena.highOut (x.rho n) (y.rho n)) b
      ((b.ready_eventually _).mono fun _ hn => (h hn le_rfl).2)
  refine ⟨((tendsto_length hx).sub hlo).congr fun n => ?_,
          (hhi.sub (tendsto_length hy)).congr fun n => ?_⟩ <;>
    simp only [DigitBand.len, f, Arena.length_lowOut, Arena.length_highOut,
      neg_zero, A.shift_zero] <;> ring

lemma Ds_lt_top {s : ℝ} (hs : 0 ≤ s) {x y : StateSpace A t ι}
      (hx : x.Localized) (hy : y.Localized) :
    x.Ds s y < ⊤ := by
  refine (Ds_anti le_rfl hs x y).trans_lt ?_
  rw [tendsto_nhds_unique (tendsto_D_rho le_rfl x y)
    (ENNReal.tendsto_ofReal (lengths hx hy).1)]
  exact ENNReal.ofReal_lt_top

lemma tendsto_real_D_rho {s : ℝ} (hs : 0 ≤ s) {x y : StateSpace A t ι}
      (hx : x.Localized) (hy : y.Localized) :
    Tendsto (fun n => Arena.D (A.shift (x.rho n) (-s)) (y.rho n))
      atTop (𝓝 (x.Ds s y).toReal) := by
  exact ((ENNReal.tendsto_toReal (Ds_lt_top hs hx hy).ne).comp
    (tendsto_D_rho hs x y)).congr fun _ => ENNReal.toReal_ofReal (pos ..)

lemma D_eq_length_low {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.D y).toReal = x.length - (x.lowOut y).length := by
  exact tendsto_nhds_unique (tendsto_real_D_rho le_rfl hx hy) (lengths hx hy).1

lemma D_eq_length_high {x y : StateSpace A t ι} (hx : x.Localized) (hy : y.Localized) :
    (x.D y).toReal = (x.highOut y).length - y.length := by
  exact tendsto_nhds_unique (tendsto_real_D_rho le_rfl hx hy) (lengths hx hy).2

end Debt

theorem DefectExtra.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts] :
    DefectExtra where
  Ds_le_liminf := Debt.lower
  finite_antitone := Debt.finite_antitone

theorem DefectLaw.of_prerequisites [Arena.Facts] [AmbientSpace.AmbientFacts] [CoreFacts]
    [CoreBoundFacts] [ComparatorRateLaw] : DefectLaw where
  tendsto_D_restrict := Debt.tendsto_D_restrict
  tendsto_D_rho := Debt.tendsto_D_rho
  D_restrict_le := Debt.D_restrict_le
  D_eq_length_low := Debt.D_eq_length_low
  D_eq_length_high := Debt.D_eq_length_high
  Ds_lt_top := Debt.Ds_lt_top
  tendsto_real_D_rho := Debt.tendsto_real_D_rho
  Ds_zero := Debt.Ds_zero
  Ds_anti := Debt.Ds_anti
  lowerSemicontinuous_Ds := Debt.lowerSemicontinuous_Ds
  Ds_chord := Debt.Ds_chord
  Ds_wCenter := Debt.Ds_wCenter
  Ds_triangle := Debt.Ds_triangle

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
