module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.PictureAPI
import OAI.NumberTheory.Langlands.EN.GeoBasic
import OAI.NumberTheory.Langlands.CAT0Basic

/-!
# Flat geometry in picture coordinates

In any common slot system, on fixed allowed bands, picture states respect
interpolation; distances scale; longitude is the total signed charge. Lens
and zero-baseline single-ray specializations are provided below.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input

open EN Analysis.Langlands.Square MT _root_.MeasureTheory Real _root_.Filter

-- Elementary facts on masks (local versions to keep dependencies small).
section

variable {I : Set ℝ} {w : ℝ} {f g : Image}

public lemma mask_add (hn : Narrow w I) (hf : Mask f I) (hg : Mask g I) :
    Mask (f + g) I := by
  apply mask_of_memLp hn (hf.reg.add hg.reg)
  · filter_upwards [hf.nonneg, hg.nonneg] with x hx hy
    exact add_nonneg hx hy
  · filter_upwards [hf.band, hg.band] with x hx hy
    contrapose!
    intro h
    rw [Pi.add_apply, not_ne_iff.mp (mt hx h), not_ne_iff.mp (mt hy h), add_zero]

public lemma mask_smul (hn : Narrow w I) (hf : Mask f I) {t : ℝ} (ht : 0 ≤ t) :
    Mask (t • f) I := by
  apply mask_of_memLp hn (hf.reg.const_smul t)
  · exact hf.nonneg.mono fun _ hx => mul_nonneg ht hx
  · exact hf.band.transfer (Eventually.of_forall fun _ h => by simp [h])

lemma frame_int (hf : Frame f) : Integrable f rays := by
  obtain ⟨a, b, h⟩ := hf.support
  let s : Set Xi := Set.univ ×ˢ Set.Icc a b
  have ms : MeasurableSet s := MeasurableSet.univ.prod measurableSet_Icc
  have hi : Integrable (s.indicator f) rays := by
    apply memLp_one_iff_integrable.mp
    refine (hf.reg.indicator ms).mono_exponent_of_measure_support_ne_top
      (fun _ h => Set.indicator_of_notMem h _) ?_ le_top
    simp [s, rays]
  apply hi.congr
  filter_upwards [h] with x hx
  by_cases hx' : x ∈ s
  · rw [Set.indicator_of_mem hx']
  · rw [Set.indicator_of_notMem hx']
    by_contra h
    exact hx' ⟨trivial, hx (Ne.symm h)⟩

end

variable {L : Lab finiteKit} {ι : Type} [Fintype ι]

def energy (L : Lab finiteKit) (p : Profile) (g : ι → Image) :=
  logCard L * (∫ a, (p a)^2 ∂ω) + ∑ i, crossEnergy p (g i)

lemma scaleEnergy (p : Profile) (g : ι → Image) (t : ℝ) :
    energy L (t • p) (t • g) = t^2 * energy L p g := by
  have main (i : ι) : crossEnergy (t • p) (t • (g i)) = t^2 * crossEnergy p (g i) := by
    unfold crossEnergy
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  unfold energy
  simp_rw [Pi.smul_apply, main]
  simp_rw [smul_eq_mul, mul_pow, integral_const_mul, ← Finset.mul_sum]
  ring

lemma warmEnergy {p : Profile} (hp : IsTap p) {g : ι → Image}
    (hg : ∀ i, Frame (g i)) :
    energy L (fun a => p a + 1) g =
      energy L p g + logCard L +
        2 * (logCard L * (∫ a, p a ∂ω) + ∑ i, ∫ x, g i x ∂rays) := by
  have pi := hp.reg.integrable le_top
  have p2 : Integrable (fun a => (p a)^2) ω := by
    simp only [sq]
    exact hp.reg.integrable_mul (memLp_one_iff_integrable.mpr pi)

  have pb : MemLp (fun x : Xi => p x.1) ⊤ rays := by
    obtain ⟨c,hc⟩ := hp.bound
    apply memLp_top_of_bound (hp.continuous.comp continuous_fst).aestronglyMeasurable c
    exact ae_rays.mono fun x hx => hc _ (arcOpen_subset_arc hx)
  have cross (i : ι) :
      crossEnergy (fun a => p a + 1) (g i) =
        crossEnergy p (g i) + 2 * ∫ x, g i x ∂rays := by
    have gi := frame_int (hg i)
    have old : Integrable (fun x => (p x.1 + g i x)^2 - (p x.1)^2) rays := by
      apply (((pb.add (hg i).reg).add pb).integrable_mul
        (memLp_one_iff_integrable.mpr gi)).congr
      filter_upwards with x
      simp only [Pi.mul_apply, Pi.add_apply]
      ring
    unfold crossEnergy
    rw [← integral_const_mul, ← integral_add old (gi.const_mul 2)]
    apply integral_congr_ae
    filter_upwards with x
    ring
  have seg : ∫ a, (p a + 1)^2 ∂ω =
      (∫ a, (p a)^2 ∂ω) + 2 * (∫ a, p a ∂ω) + 1 := by
    calc
      _ = ∫ a, ((p a)^2 + 2 * p a) + 1 ∂ω := by
        apply integral_congr_ae
        filter_upwards with x
        ring
      _ = _ := by
        have h : Integrable (fun a => (p a)^2 + 2 * p a) ω := p2.add (pi.const_mul 2)
        rw [integral_add h (integrable_const _),
          integral_add p2 (pi.const_mul 2), integral_const_mul]
        simp
  unfold energy
  simp_rw [seg, cross, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

variable {K : Type} [Field K] {T : Thermal K} {G : Geo finiteKit}
  [PictureAPI] (C : Input T G)
  {q : ℕ} {y : T.Tag → ι → L → K}
  {p p' : Profile} {g g' : ι → Image}

lemma equation (hy : T.Fresh q y) (hp : IsTap p) (hp' : IsTap p')
    (hg : ∀ i, ∃ I, Narrow (log q) I ∧ Mask (g i) I ∧ Mask (g' i) I) :
    dist (C.picture L p g y) (C.picture L p' g' y) ^ 2 =
      energy L (p - p') (g - g') :=
  C.pictureLaw.metric L hy hp hp' hg

lemma proportion (hy : T.Fresh q y) (hp : IsTap p) (hp' : IsTap p')
    (hg : ∀ i, ∃ I, Narrow (log q) I ∧ Mask (g i) I ∧ Mask (g' i) I)
    {p₀ p₁ : Profile} {g₀ g₁ : ι → Image}
    (h₀ : IsTap p₀) (h₁ : IsTap p₁)
    (hg₁ : ∀ i, ∃ I, Narrow (log q) I ∧ Mask (g₀ i) I ∧ Mask (g₁ i) I)
    {t : ℝ} (ht : 0 ≤ t)
    (ep : p - p' = t • (p₀ - p₁))
    (eg : g - g' = t • (g₀ - g₁)) :
    dist (C.picture L p g y) (C.picture L p' g' y) =
      t * dist (C.picture L p₀ g₀ y) (C.picture L p₁ g₁ y) := by

  apply (sq_eq_sq₀ dist_nonneg (by positivity)).mp
  rw [C.equation hy hp hp' hg, mul_pow, C.equation hy h₀ h₁ hg₁, ep, eg, scaleEnergy]

public section

lemma dist_picture_smul (hy : T.Fresh q y) (hp : IsTap p) (hp' : IsTap p')
    (hg : ∀ i, ∃ I, Narrow (log q) I ∧ Mask (g i) I ∧ Mask (g' i) I)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (C.picture L (t • p) (t • g) y) (C.picture L (t • p') (t • g') y) =
      t * dist (C.picture L p g y) (C.picture L p' g' y) := by
  refine C.proportion hy (hp.smul ht) (hp'.smul ht) ?_ hp hp' hg ht
    (smul_sub ..).symm (smul_sub ..).symm
  intro i
  obtain ⟨I,hn,h,h'⟩ := hg i
  exact ⟨I,hn,mask_smul hn h ht, mask_smul hn h' ht⟩

lemma interp_picture (hy : T.Fresh q y) (hp : IsTap p) (hp' : IsTap p')
    (hg : ∀ i, ∃ I, Narrow (log q) I ∧ Mask (g i) I ∧ Mask (g' i) I)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (C.picture L p g y) (C.picture L p' g' y) t =
      C.picture L ((1-t) • p + t • p') ((1-t) • g + t • g') y := by
  have h₁ := sub_nonneg.mpr ht'
  have hm := (hp.smul h₁).add (hp'.smul ht)

  symm
  apply eq_interp ht ht'
  · rw [dist_comm]
    exact (C.proportion hy hp hm
      (fun i => by
        obtain ⟨I,hn,h,h'⟩ := hg i
        exact ⟨I,hn,h,mask_add hn (mask_smul hn h h₁) (mask_smul hn h' ht)⟩)
      hp hp' hg ht
      (by rw [sub_smul, one_smul, smul_sub]; abel)
      (by rw [sub_smul, one_smul, smul_sub]; abel)).le
  · exact (C.proportion hy hm hp'
      (fun i => by
        obtain ⟨I,hn,h,h'⟩ := hg i
        exact ⟨I,hn,mask_add hn (mask_smul hn h h₁) (mask_smul hn h' ht),h'⟩)
      hp hp' hg h₁
      (by rw [smul_sub, sub_smul _ _ p', one_smul]; abel)
      (by rw [smul_sub, sub_smul _ _ g', one_smul]; abel)).le

lemma picture_origin (hy : T.Fresh q y) : C.picture L 0 0 y = 0 :=
  (C.pictureLaw.zero L (IsTap.const 0) hy).trans (C.pictureLaw.lens_zero L)

lemma norm_picture (hy : T.Fresh q y) (hp : IsTap p)
    (hg : ∀ i, ∃ I, Narrow (log q) I ∧ Mask (g i) I) :
    dist (C.picture L p g y) 0 ^ 2 =
      logCard L * (∫ a, (p a)^2 ∂ω) + ∑ i, crossEnergy p (g i) := by
  rw [← C.picture_origin hy, C.equation hy hp (show IsTap 0 from IsTap.const 0)
    (fun i => by obtain ⟨I,hn,h⟩ := hg i; exact ⟨I,hn,h,mask_zero _⟩)]
  rw [sub_zero, sub_zero]
  rfl

lemma lon_picture (hy : T.Fresh q y) (hp : IsTap p)
    (hg : ∀ i, ∃ I, Narrow (log q) I ∧ Mask (g i) I) :
    lon (C.picture L p g y) =
      logCard L * (∫ a, p a ∂ω) + ∑ i, ∫ x, g i x ∂rays := by
  have h := dist_warm_zero_sq (C.picture L p g y) 1
  rw [C.pictureLaw.warm_picture L hp hy hg,
    C.norm_picture hy (show IsTap (fun a => p a + 1) from hp.add (IsTap.const 1)) hg,
    C.norm_picture hy hp hg, C.pictureLaw.rate] at h

  have e := warmEnergy (L := L) hp (g := g)
    (fun i => by obtain ⟨_,_,h⟩ := hg i; exact h.toFrame)
  unfold energy at e
  linarith

section Lens

variable (L)

omit [PictureAPI] in
private lemma no_slots (T : Thermal K) : T.Fresh 2 (0 : T.Tag → Empty → L → K) :=
  fun _ _ => .empty

lemma dist_lens (hp : IsTap p) (hp' : IsTap p') :
    dist (C.lens L p) (C.lens L p') ^ 2 =
      logCard L * (∫ a, (p a - p' a)^2 ∂ω) := by
  unfold lens
  rw [C.pictureLaw.metric L (no_slots L T) hp hp' (fun i => i.elim)]
  simp

lemma norm_lens (hp : IsTap p) :
    dist (C.lens L p) 0 ^ 2 = logCard L * (∫ a, (p a)^2 ∂ω) := by
  unfold lens
  rw [C.norm_picture (no_slots L T) hp (fun i => i.elim)]
  simp

lemma lon_lens (hp : IsTap p) :
    lon (C.lens L p) = logCard L * ∫ a, p a ∂ω := by
  unfold lens
  rw [C.lon_picture (no_slots L T) hp (fun i => i.elim)]
  simp

lemma dist_lens_smul (hp : IsTap p) (hp' : IsTap p') {t : ℝ} (ht : 0 ≤ t) :
    dist (C.lens L (t • p)) (C.lens L (t • p')) =
      t * dist (C.lens L p) (C.lens L p') := by
  simpa only [smul_zero, lens] using C.dist_picture_smul (g := 0) (g' := 0)
    (no_slots L T) hp hp' (fun i => i.elim) ht

lemma interp_lens (hp : IsTap p) (hp' : IsTap p')
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (C.lens L p) (C.lens L p') t =
      C.lens L ((1-t) • p + t • p') := by
  unfold lens
  rw [C.interp_picture (no_slots L T) hp hp' (fun i => i.elim) ht ht',
    smul_zero, smul_zero, add_zero]

end Lens

section Ray

variable {z : T.Tag → L → K} {f f' : Image}

omit [PictureAPI] in
private lemma tap_zero : IsTap 0 := IsTap.const 0

lemma ray_origin (hz : T.Slot q z) : C.ray L 0 0 z = 0 :=
  C.picture_origin hz

lemma dist_ray (hz : T.Slot q z)
    (hf : ∃ I, Narrow (log q) I ∧ Mask f I ∧ Mask f' I) :
    dist (C.ray L 0 f z) (C.ray L 0 f' z) ^ 2 =
      ∫ x, (f x - f' x)^2 ∂rays := by
  unfold ray
  rw [C.pictureLaw.metric L hz tap_zero tap_zero (fun _ => hf)]
  simp [crossEnergy]

lemma norm_ray (hz : T.Slot q z)
    (hf : ∃ I, Narrow (log q) I ∧ Mask f I) :
    dist (C.ray L 0 f z) 0 ^ 2 = ∫ x, (f x)^2 ∂rays := by
  unfold ray
  rw [C.norm_picture hz tap_zero (fun _ => hf)]
  simp [crossEnergy]

lemma lon_ray (hz : T.Slot q z)
    (hf : ∃ I, Narrow (log q) I ∧ Mask f I) :
    lon (C.ray L 0 f z) = ∫ x, f x ∂rays := by
  unfold ray
  rw [C.lon_picture hz tap_zero (fun _ => hf)]
  simp

lemma dist_ray_smul (hz : T.Slot q z)
    (hf : ∃ I, Narrow (log q) I ∧ Mask f I ∧ Mask f' I)
    {t : ℝ} (ht : 0 ≤ t) :
    dist (C.ray L 0 (t • f) z) (C.ray L 0 (t • f') z) =
      t * dist (C.ray L 0 f z) (C.ray L 0 f' z) := by
  have h := C.dist_picture_smul (g := fun _ => f) (g' := fun _ => f') hz
    tap_zero tap_zero (fun _ => hf) ht
  rw [smul_zero] at h
  exact h

lemma interp_ray (hz : T.Slot q z)
    (hf : ∃ I, Narrow (log q) I ∧ Mask f I ∧ Mask f' I)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    interp (C.ray L 0 f z) (C.ray L 0 f' z) t =
      C.ray L 0 ((1-t) • f + t • f') z := by
  unfold ray
  rw [C.interp_picture hz tap_zero tap_zero (fun _ => hf) ht ht',
    smul_zero, smul_zero, add_zero]
  rfl

end Ray

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Input
