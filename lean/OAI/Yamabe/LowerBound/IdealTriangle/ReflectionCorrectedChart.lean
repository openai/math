module

public import OAI.Yamabe.LowerBound.IdealTriangle.Coordinates
import OAI.Yamabe.LowerBound.IdealTriangle.KleinDisk
import OAI.Yamabe.LowerBound.IdealTriangle.ReflectionSymmetry

/-!
Modify the triangle parametrization near the seams to commute with reflections while
preserving the given cuff coordinates.
-/

namespace OAI

noncomputable section

namespace Yamabe.LowerBound.IdealTriangle
open Set Filter Topology Yamabe.Surgery.Klein Yamabe.Manifolds Symmetrization

local notation "B" => ℝ × ℝ
local notation "I" => Fin 3
local notation "sgn" => SignType.sign

namespace ReflectionCorrection

/-! ## Seam coordinates

Use the two models’ cusp coordinates for an adjacent cuff and center
so the seam is at second coordinate zero.
-/

def flip (p : B) : B := (p.1, 1/4 - p.2)

def sourceChart (i : I) : B → B := flip ∘ toCuff (i-1)
def sourceInverse (i : I) : B → B := fromCuff (i-1) ∘ flip
def targetChart (i : I) : B → B := flip ∘ cuspCoordinates (i-1)
def targetInverse (i : I) : B → B := fromCuspCoordinates (i-1) ∘ flip

variable {x : B} {i : I}

theorem localDiffeomorphismAt_flip (x : B) : LocalInverseAt ⊤ flip flip x := by
  have hs : Smooth ⊤ flip := Smooth.of_contDiff (by unfold flip; fun_prop)
  have he (p : B) : flip (flip p) = p := by simp [flip]
  exact ⟨hs _, hs _, Eventually.of_forall he, Eventually.of_forall he⟩

theorem localDiffeomorphismAt_sourceChart (i : I) (hx : x ∈ D) : LocalInverseAt ⊤
    (sourceChart i) (sourceInverse i) x :=
  (localDiffeomorphismAt_flip _).comp (localInverse_cuffCoordinates _ hx)

theorem localDiffeomorphismAt_targetChart (i : I) (hx : x ∈ kleinDisk) : LocalInverseAt ⊤
    (targetChart i) (targetInverse i) x :=
  (localDiffeomorphismAt_flip _).comp (localInverse_cuspCoordinates _ hx)

theorem sourceChart_sign (i : I) (hx : x ∈ D) : sgn (barycentric i x) = sgn (sourceChart i x).2 := by
  simpa only [sourceChart, flip, Function.comp_apply, sub_add_cancel] using barycentric_sign_cuffCoordinates (i-1) hx

theorem targetChart_sign (i : I) (hx : x ∈ kleinDisk) : sgn (barycentric i x) = sgn
    (targetChart i x).2 := by
  simpa only [targetChart, flip, Function.comp_apply, sub_add_cancel] using barycentric_sign_cuspCoordinates (i-1) hx

theorem sourceChart_seam (i : I) (hx : x ∈ D) : (sourceChart i x).2 = 0 ↔ q i x = -1 := by
  rw [← sign_eq_zero_iff, ← sourceChart_sign _ hx, sign_eq_zero_iff, barycentric]
  constructor <;> intro <;> linarith

theorem reflect_tendsto (hx : x ∈ D) (he : q i x = -1) :
    Tendsto (reflect i) (𝓝 x) (𝓝 x) := by
  have hfix : reflect i x = x := by
    rw [reflect, show (-(toSeam i x).1, (toSeam i x).2) = toSeam i x from
      Prod.ext (by simp [(toSeam_zero i hx).mpr he]) rfl, fromSeam_toSeam i hx]
  simpa only [hfix] using (contDiffAt_reflect i hx).continuousAt.tendsto

theorem sourceChart_reflect (i : I) (hx : x ∈ D) :
    sourceChart i (reflect i x) = reflection (sourceChart i x) := by
  have h := reflect_fromCuff_next (i-1) (toCuff (i-1) x)
  rw [sub_add_cancel, fromCuff_toCuff _ hx] at h
  simp [h, sourceChart, toCuff_fromCuff, reflection_apply, flip]
  ring

theorem targetChart_mirror (i : I) (hx : x ∈ kleinDisk) :
    targetChart i (mirror i x) = reflection (targetChart i x) := by
  have h := cuspCoordinates_mirror_next (i-1) hx
  rw [sub_add_cancel] at h
  simp [targetChart, h, reflection_apply, flip]
  ring

theorem mirror_targetInverse (i : I) (p : B) :
    mirror i (targetInverse i p) = targetInverse i (reflection p) := by
  have h := mirror_fromCuspCoordinates_next (i-1) (flip p)
  rw [sub_add_cancel] at h
  have he : ((flip p).1, 1/2 - (flip p).2) = flip (reflection p) := by
    simp [flip, reflection_apply]
    ring
  rw [he] at h
  exact h

/-! ## The modification -/

variable {f : B → B}

/-- f in the seam charts. -/
def localMap (f : B → B) (i : I) := targetChart i ∘ f ∘ sourceInverse i

open scoped Classical in
def correctedMap (f : B → B) (i : I) (r : ℝ) (x : B) : B :=
  if f x ∈ kleinDisk then targetInverse i (blend (localMap f i) r (sourceChart i x)) else f x

theorem localMap_sourceChart (f : B → B) (i : I) (hx : x ∈ D) :
    localMap f i (sourceChart i x) = targetChart i (f x) := by
  exact congrArg (targetChart i ∘ f) (localDiffeomorphismAt_sourceChart i hx).eq

theorem correctedMap_far {r : ℝ} (hr : 0 < r) (hx : x ∈ D) (h : r < |(sourceChart i x).2|) :
    correctedMap f i r x = f x := by
  unfold correctedMap
  split
  · rename_i hb
    rw [blend_far hr h, localMap_sourceChart _ _ hx, (localDiffeomorphismAt_targetChart i hb).eq]
  · rfl

theorem correctedMap_eq (r : ℝ) (hx : x ∈ D) (h : f (reflect i x) = mirror i (f x)) :
    correctedMap f i r x = f x := by
  unfold correctedMap
  split
  · rename_i hb
    have he : localMap f i (reflection (sourceChart i x)) = reflection (localMap f i (sourceChart i x)) := by
      rw [← sourceChart_reflect _ hx, localMap_sourceChart _ _ (reflect_mem_D ..), localMap_sourceChart _ _ hx,
        h, targetChart_mirror _ hb]
    rw [blend_eq he, localMap_sourceChart _ _ hx, (localDiffeomorphismAt_targetChart i hb).eq]
  · rfl

/-- Reflection compatibility, along a specified seam. -/
def RespectsReflection (f : B → B) (i : I) : Prop :=
  ∀ x ∈ panelCore, q i x = -1 → f ∘ reflect i =ᶠ[𝓝 x] mirror i ∘ f

theorem kleinDisk_near (hf : PanelParametrization f) (hx : x ∈ panelCore) :
    ∀ᶠ y in 𝓝 x, f y ∈ kleinDisk :=
  (hf.localDiffeomorphismAt hx).smoothAt.continuousAt (isOpen_kleinDisk.mem_nhds (hf.mem_kleinDisk hx))

theorem disk_near (hx : x ∈ D) : ∀ᶠ y in 𝓝 x, y ∈ D :=
  isOpen_D.mem_nhds hx

theorem compatible_correctedMap (hf : PanelParametrization f) (i : I) (r : ℝ) :
    RespectsReflection (correctedMap f i r) i := by
  intro x hx he
  have hd := panelCore_subset_chartDomain hx
  have hm := (localDiffeomorphismAt_sourceChart i hd).smoothAt.continuousAt.eventually
    (blend_reflect (f := localMap f i) ((sourceChart_seam i hd).mpr he) r)
  filter_upwards [disk_near hd, kleinDisk_near hf hx,
    (reflect_tendsto hd he).eventually (kleinDisk_near hf hx), hm] with y hy hy₁ hy₂ hm'
  simp [correctedMap, hy₁, hy₂, mirror_targetInverse, sourceChart_reflect i hy, hm']

/-! ## Uniform control along the open seam -/

structure PreservesPanelAt (f : B → B) (x : B) : Prop where
  localDiffeomorphismAt : LocalDiffeomorphismAt ⊤ f x
  mem_kleinDisk : f x ∈ kleinDisk
  preserves_side (j : I) : sgn (barycentric j (f x)) = sgn (barycentric j x)

theorem localMap_sign (hf : PanelParametrization f) (hx : x ∈ panelCore) (i : I) :
    ∀ᶠ p in 𝓝 (sourceChart i x), sgn (localMap f i p).2 = sgn p.2 := by
  have hd := panelCore_subset_chartDomain hx
  rw [(localDiffeomorphismAt_sourceChart i hd).localDiffeomorphismAt.localHomeomorphismAt.eventually_iff]
  filter_upwards [disk_near hd, kleinDisk_near hf hx, hf.preserves_side hx i] with y hy hb he
  rw [localMap_sourceChart _ _ hy, ← targetChart_sign _ hb, he, sourceChart_sign _ hy]

theorem convex_sign (s : SignType) : Convex ℝ {p : B | sgn p.2 = s} := by
  suffices Convex ℝ {a : ℝ | sgn a = s} from this.linear_preimage (LinearMap.snd ..)
  cases s
  · simp only [SignType.zero_eq_zero, sign_eq_zero_iff]
    exact convex_singleton _
  · simp only [SignType.neg_eq_neg_one, sign_eq_neg_one_iff]
    exact convex_Iio _
  · simp only [SignType.pos_eq_one, sign_eq_one_iff]
    exact convex_Ioi _

theorem blend_sign (hx : x.2 = 0) (hs : ∀ᶠ p in 𝓝 x, sgn (f p).2 = sgn p.2) :
    ∀ᶠ p in 𝓝 x, ∀ r, sgn (blend f r p).2 = sgn p.2 := by
  have ht := reflection.continuous.tendsto x
  rw [reflection_fix hx] at ht
  filter_upwards [hs, ht.eventually hs] with p hp hR r
  apply blend_mem (convex_sign _) hp _ r
  show sgn (- (f (reflection p)).2) = _
  rw [Left.sign_neg, hR]
  simp [reflection_apply, Left.sign_neg]

theorem separated (hx : x ∈ panelCore) (he : q i x = -1) {j : I} (hne : j ≠ i) :
    0 < barycentric j x := by
  have hd := panelCore_subset_chartDomain hx
  have he0 := (toSeam_zero i hd).mpr he
  have hj := (toSeam_apart hd (he0.trans_lt width_pos)).2 j hne
  have hj0 : q j x ≠ -1 := mt (toSeam_zero j hd).mpr (width_pos.trans hj).ne'
  unfold barycentric
  linarith [lt_of_le_of_ne (hx j).1 (Ne.symm hj0)]

theorem separated_near (hx : x ∈ panelCore) (he : q i x = -1) :
    ∀ᶠ y in 𝓝 x, ∀ j ≠ i, 0 < barycentric j y := by
  rw [eventually_all]
  intro j
  rw [eventually_all]
  intro hj
  exact (barycentric_cont j).continuousAt.eventually (eventually_gt_nhds (separated hx he hj))

/-- PreservesPanelAt behavior near an open seam point, uniformly in the width.
The difficult ingredient is `blend_regular`. -/
theorem preservesPanelAt_near (hf : PanelParametrization f) (hx : x ∈ panelCore) (he : q i x = -1) :
    ∀ᶠ y in 𝓝 x, ∀ r, PreservesPanelAt (correctedMap f i r) y := by
  have hd := panelCore_subset_chartDomain hx
  have hu := (sourceChart_seam i hd).mpr he
  have hsign := localMap_sign hf hx i
  have hm : ∀ᶠ p in 𝓝 (sourceChart i x), p.2 = 0 → (localMap f i p).2 = 0 :=
    hsign.mono fun _ hp e => by rwa [← sign_eq_zero_iff, hp, sign_eq_zero_iff]
  have hs := localDiffeomorphismAt_sourceChart i hd
  have ht := localDiffeomorphismAt_targetChart i (hf.mem_kleinDisk hx)
  have hl : LocalDiffeomorphismAt ⊤ (localMap f i) (sourceChart i x) :=
    (ht.localDiffeomorphismAt.comp (hf.localDiffeomorphismAt hx)).comp_of_eq hs.symm.localDiffeomorphismAt hs.eq
  -- Properties needed at the output of the blend.
  have hout : ∀ᶠ z in 𝓝 (localMap f i (sourceChart i x)),
      LocalInverseAt ⊤ (targetInverse i) (targetChart i) z ∧
      targetInverse i z ∈ kleinDisk ∧
      ∀ j ≠ i, 0 < barycentric j (targetInverse i z) := by
    rw [localMap_sourceChart _ _ hd]
    refine ht.symm.eventually.and (ht.symm.localDiffeomorphismAt.continuousAt.eventually (show
      ∀ᶠ w in _, w ∈ kleinDisk ∧ ∀ j ≠ i, 0 < barycentric j w from ?_))
    rw [ht.eq]
    refine Eventually.and (show ∀ᶠ w in 𝓝 (f x), w ∈ kleinDisk from
      isOpen_kleinDisk.mem_nhds (hf.mem_kleinDisk hx)) ?_
    refine eventually_all.mpr fun j => eventually_all.mpr fun hj =>
      (barycentric_cont j).continuousAt.eventually (eventually_gt_nhds ?_)
    rw [← sign_eq_one_iff, (hf.preserves_side hx j).self_of_nhds]
    exact sign_pos (separated hx he hj)
  have ht' := blend_near hu hl.continuousAt (hm.self_of_nhds hu) hout
  filter_upwards [disk_near hd, (kleinDisk_near hf hx).eventually_nhds,
    hs.localDiffeomorphismAt.continuousAt.eventually (blend_regular hu hl hm),
    hs.localDiffeomorphismAt.continuousAt.eventually ht',
    hs.localDiffeomorphismAt.continuousAt.eventually (blend_sign hu hsign),
    separated_near hx he] with y hy hb hl' ht'' hsig hpos r
  obtain ⟨hv, hvb, hvp⟩ := ht'' r
  refine ⟨?_, ?_, ?_⟩
  · exact ((hv.localDiffeomorphismAt.comp (hl' r)).comp (localDiffeomorphismAt_sourceChart i hy).localDiffeomorphismAt).congr (by
      filter_upwards [hb] with p hp
      simp [correctedMap, hp])
  · rwa [correctedMap, ite_eq_left hb.self_of_nhds]
  · intro j
    rw [correctedMap, ite_eq_left hb.self_of_nhds]
    by_cases hj : j = i
    · subst j
      rw [targetChart_sign _ hvb, hv.eq, hsig, sourceChart_sign i hy]
    · rw [sign_pos (hpos j hj), sign_pos (hvp j hj)]

/-! ## Endpoints and compactness -/

theorem cuff_model_reflect {j : I} (hne : i ≠ j) (hx : x ∈ D) :
    fromCuspCoordinates j (toCuff j (reflect i x)) = mirror i (fromCuspCoordinates j (toCuff j x)) := by
  obtain ⟨p, rfl⟩ : ∃ p, x = fromCuff j p := ⟨_, (fromCuff_toCuff j hx).symm⟩
  have ha : ∀ i j : I, i ≠ j → i = j+1 ∨ i = j-1 := by decide
  rcases ha i j hne with rfl | rfl
  · rw [reflect_fromCuff_next, toCuff_fromCuff, toCuff_fromCuff, mirror_fromCuspCoordinates_next]
  · rw [reflect_fromCuff_prev, toCuff_fromCuff, toCuff_fromCuff, mirror_fromCuspCoordinates_prev]

theorem unchanged_endpoint (hf : PanelParametrization f) (hx : x ∈ hex) (hp : x ∉ panelCore)
    (he : q i x = -1) :
    ∀ᶠ y in 𝓝 x, ∀ r, correctedMap f i r y = f y := by
  have hd : x ∈ D := (hex_subset_half hx).1.1
  obtain ⟨j, hj⟩ := not_forall.mp hp
  have hj1 : q j x = 1 := (abs_le.mp (hx j)).2.eq_of_not_lt
    (fun hl => hj ⟨(abs_le.mp (hx j)).1, hl⟩)
  have hne : i ≠ j := by rintro rfl; linarith
  obtain ⟨r, hr, hc⟩ := hf.cuff
  have eq := hc j hx (by rwa [(toCuff_zero j hd).mpr hj1])
  filter_upwards [disk_near hd, eq, (reflect_tendsto hd he).eventually eq] with y hy eq₁ eq₂ s
  exact correctedMap_eq s hy (by rw [eq₂, eq₁]; exact cuff_model_reflect hne hy)

/-- Either the germ is unchanged or it is good and away from other seams
and cuffs. -/
def AdmissibleCorrection (f g : B → B) (i : I) (r : ℝ) (x : B) : Prop :=
  g =ᶠ[𝓝 x] f ∨
    ((∀ᶠ y in 𝓝 x, PreservesPanelAt g y) ∧ (∀ j ≠ i, 0 < barycentric j x) ∧ ∀ j, r < (toCuff j x).1)

theorem uniform (P : ℝ → B → Prop) (l : Filter ℝ)
    (h : ∀ x ∈ hex, ∀ᶠ p in l ×ˢ 𝓝 x, P p.1 p.2) :
    ∀ᶠ r in l, ∀ x ∈ hex, P r x := by
  have hp : ∀ᶠ p in l ×ˢ (𝓝ˢ hex), P p.1 p.2 :=
    isCompact_hex.mem_prod_nhdsSet_of_forall h
  exact hp.curry.mono fun _ hr => hr.self_of_nhdsSet

theorem admissibleCorrection_correctedMap (hf : PanelParametrization f) (i : I) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ hex, AdmissibleCorrection f (correctedMap f i r) i r x := by
  refine uniform (fun r => AdmissibleCorrection f (correctedMap f i r) i r) _ ?_
  intro x hx
  let l := (𝓝[>] (0 : ℝ)) ×ˢ 𝓝 x
  have hy : Tendsto Prod.snd l (𝓝 x) := tendsto_snd
  have hr : Tendsto Prod.fst l (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hd : x ∈ D := (hex_subset_half hx).1.1
  by_cases he : q i x = -1
  · by_cases hp : x ∈ panelCore
    · have deep : ∀ᶠ p in l, ∀ j, p.1 < (toCuff j p.2).1 :=
        eventually_all.mpr fun j =>
          hr.eventually_lt ((contDiffAt_toCuff j hd).continuousAt.fst.tendsto.comp hy)
            (cuffRadius_pos hp j)
      filter_upwards [hy.eventually (preservesPanelAt_near hf hp he).eventually_nhds,
        hy.eventually (separated_near hp he), deep] with p hg hj hd'
      exact Or.inr ⟨hg.mono (fun y h => h p.1), hj, hd'⟩
    · filter_upwards [hy.eventually (unchanged_endpoint hf hx hp he).eventually_nhds]
        with p heq
      exact Or.inl (heq.mono fun y h => h p.1)
  · obtain ⟨b, hb, hbx⟩ := exists_between (abs_pos.mpr (mt (sourceChart_seam i hd).mp he))
    have eq : ∀ᶠ y in 𝓝 x, ∀ r ∈ Ioo 0 b, correctedMap f i r y = f y := by
      filter_upwards [disk_near hd,
        (localDiffeomorphismAt_sourceChart i hd).localDiffeomorphismAt.continuousAt.snd.abs.eventually (eventually_gt_nhds hbx)]
        with y hyd hyv r hr
      exact correctedMap_far hr.1 hyd (hr.2.trans hyv)
    have far : ∀ᶠ p in l, p.1 ∈ Ioo 0 b :=
      tendsto_fst.eventually (Ioo_mem_nhdsGT hb)
    filter_upwards [hy.eventually eq.eventually_nhds, far] with p heq hp
    exact Or.inl (heq.mono fun y h => h p.1 hp)

/-! ## Working through all seams -/

variable {g : B → B} {r : ℝ}

theorem admissibleCorrection_bridge (hf : PanelParametrization f) (hr : 0 < r)
    (hs : ∀ x ∈ hex, AdmissibleCorrection f g i r x) : PanelParametrization g where
  localDiffeomorphismAt hx := by
    rcases hs _ (panelCore_subset hx) with h | ⟨h, -⟩
    · exact (hf.localDiffeomorphismAt hx).congr h
    · exact h.self_of_nhds.localDiffeomorphismAt
  mem_kleinDisk hx := by
    rcases hs _ (panelCore_subset hx) with h | ⟨h, -⟩
    · rw [h.eq_of_nhds]
      exact hf.mem_kleinDisk hx
    · exact h.self_of_nhds.mem_kleinDisk
  preserves_side hx j := by
    rcases hs _ (panelCore_subset hx) with h | ⟨h, -⟩
    · filter_upwards [h, hf.preserves_side hx j] with y hy hfy
      rwa [hy]
    · exact h.mono fun _ hy => hy.preserves_side j
  cuff := by
    obtain ⟨a, ha, hc⟩ := hf.cuff
    refine ⟨min a r, lt_min ha hr, fun j _ hx hd => ?_⟩
    rcases hs _ hx with h | ⟨-, -, h⟩
    · exact h.trans (hc j hx (lt_min_iff.mp hd).1)
    · exact False.elim ((h j).asymm (lt_min_iff.mp hd).2)

theorem admissibleCorrection_compatible (hs : ∀ x ∈ hex, AdmissibleCorrection f g i r x)
    {j : I} (hne : j ≠ i) (hc : RespectsReflection f j) :
    RespectsReflection g j := by
  intro x hx he
  rcases hs _ (panelCore_subset hx) with h | ⟨-, h, -⟩
  · exact (h.comp_tendsto (reflect_tendsto (panelCore_subset_chartDomain hx) he)).trans
      ((hc x hx he).trans (h.symm.fun_comp _))
  · specialize h j hne
    simp [barycentric, he] at h

theorem exists_parametrization_preserving_reflections (hf : PanelParametrization f) (s : Finset I) :
    ∃ g, PanelParametrization g ∧ ∀ i ∈ s, RespectsReflection g i := by
  induction s using Finset.induction with
  | empty => exact ⟨f, hf, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨g, hg, hc⟩ := ih
    obtain ⟨r, hr, hs⟩ := (eventually_mem_nhdsWithin.and (admissibleCorrection_correctedMap hg i)).exists
    refine ⟨correctedMap g i r, admissibleCorrection_bridge hg hr hs, ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact compatible_correctedMap hg _ _
    · exact admissibleCorrection_compatible hs (ne_of_mem_of_not_mem hj hi) (hc j hj)

end ReflectionCorrection

/-- Modify a panel parametrization to respect reflections along the seams. -/
public theorem exists_symmetricParametrization (h : ∃ f, PanelParametrization f) :
    ∃ f, SymmetricParametrization f := by
  obtain ⟨f, hf⟩ := h
  obtain ⟨g, hg, hc⟩ := ReflectionCorrection.exists_parametrization_preserving_reflections hf Finset.univ
  exact ⟨g, hg, fun hx i => hc i (Finset.mem_univ _) _ hx⟩

end Yamabe.LowerBound.IdealTriangle

end

end OAI
