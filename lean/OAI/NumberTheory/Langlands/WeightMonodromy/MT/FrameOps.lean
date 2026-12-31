module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Frames
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Basic frame calculations

Essential bounds, energies, Lp, scaling and band masks.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square Filter MeasureTheory Set

variable {f g : Image} {I J : Set ℝ} {t u : ℝ}

lemma ae_le_of_memLp_top {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (h : MemLp f ⊤ μ) : ∃ t : ℝ, 0 ≤ t ∧ ∀ᵐ x ∂μ, |f x| ≤ t := by
  have hf := memLp_iff.mp h
  rw [eLpNorm_exponent_top h.aestronglyMeasurable] at hf
  refine ⟨_, ENNReal.toReal_nonneg (a := eLpNormEssSup f μ), ?_⟩
  filter_upwards [enorm_ae_le_eLpNormEssSup f μ] with x hx
  simpa using ENNReal.toReal_mono hf.ne hx

lemma TopLE.weaken (h : TopLE f t) (e : g ≤ᵐ[rays] f) : TopLE g t :=
  (h.and e).mono fun _ k => k.2.trans k.1

lemma TopLE.enlarge (h : TopLE f t) (e : t ≤ u) : TopLE f u :=
  h.mono fun _ k => k.trans e

lemma EnergyLE.enlarge (h : EnergyLE f t) (e : t ≤ u) : EnergyLE f u :=
  h.mono fun _ k => k.trans e

lemma TopLE.sup (h : TopLE f t) (k : TopLE g t) : TopLE (f ⊔ g) t :=
  (h.and k).mono fun _ hk => max_le hk.1 hk.2

lemma Frame.bound (hf : Frame f) : ∃ t, 0 ≤ t ∧ TopLE f t := by
  obtain ⟨t,ht,h⟩ := ae_le_of_memLp_top hf.reg
  exact ⟨t, ht, h.mono fun _ k => (le_abs_self _).trans k⟩

lemma Frame.meas (hf : Frame f) : AEMeasurable f rays :=
  hf.reg.aestronglyMeasurable.aemeasurable

lemma TopLE.energy (h : TopLE f t) (ht : 0 ≤ t) (b : InBand f I) {a} (ha : a ∈ lowerBounds I) :
    EnergyLE f (Real.exp (-a) * t) := by
  filter_upwards [h,b] with x hx bx
  rcases eq_or_ne (f x) 0 with e | e
  · rw [e,mul_zero]; positivity
  exact mul_le_mul_of_nonneg (Real.exp_le_exp.mpr (neg_le_neg (ha (bx e)))) hx (radius_pos x).le ht

lemma Frame.energy_bound (hf : Frame f) : ∃ m, 0 ≤ m ∧ EnergyLE f m := by
  obtain ⟨_, ht, h⟩ := hf.bound
  obtain ⟨a,_,b⟩ := hf.support
  exact ⟨_, mul_nonneg (Real.exp_pos _).le ht, h.energy ht b (a := a) fun _ hx => hx.1⟩

lemma mask_of_topLE {w} (hi : Narrow w I) (ha : AEMeasurable f rays)
    (hl : ∀ᵐ x ∂rays, 0 ≤ f x) (hu : TopLE f t) (hb : InBand f I) : Mask f I := by
  refine mask_of_memLp hi (memLp_top_of_bound ha.aestronglyMeasurable t ?_) hl hb
  filter_upwards [hl,hu] with x hx hu
  rwa [Real.norm_of_nonneg hx]

lemma InBand.indicator_eq (hb : InBand f I) :
    (univ ×ˢ I).indicator f =ᵐ[rays] f := by
  filter_upwards [hb] with x hx
  by_cases h : f x = 0
  · simp [Set.indicator,h]
  · exact indicator_of_mem (show x ∈ univ ×ˢ I from ⟨trivial,hx h⟩) _

lemma rays_band (I : Set ℝ) : rays (univ ×ˢ I) = volume I := by
  rw [rays,Measure.prod_prod,measure_univ,one_mul]

lemma Narrow.measure_lt_top {w} (hi : Narrow w I) : rays (univ ×ˢ I) < ⊤ := by
  rw [rays_band]
  obtain ⟨_,h⟩ := hi
  exact (measure_mono h).trans_lt measure_Icc_lt_top

lemma Frame.memLp (hf : Frame f) (p : ENNReal) : MemLp f p rays := by
  obtain ⟨t,ht,h⟩ := hf.bound
  obtain ⟨a,b,hb⟩ := hf.support
  have hi : Narrow (b-a) (Icc a b) := narrow_Icc le_rfl
  refine (memLp_indicator_const p (MeasurableSet.univ.prod measurableSet_Icc) t
    (Or.inr hi.measure_lt_top.ne)).mono' hf.reg.aestronglyMeasurable ?_
  filter_upwards [hb.indicator_eq,h,hf.nonneg] with x hx h h0
  rw [Real.norm_of_nonneg h0, ← hx]
  by_cases hx : x ∈ univ ×ˢ Icc a b
  · rwa [indicator_of_mem hx,indicator_of_mem hx]
  · rw [indicator_of_notMem hx,indicator_of_notMem hx]

lemma Frame.integrable (hf : Frame f) : Integrable f rays := memLp_one_iff_integrable.mp (hf.memLp _)

lemma Frame.integrable_sq (hf : Frame f) : Integrable (fun x => f x ^ 2) rays :=
  (hf.memLp 2).integrable_sq

lemma Frame.integrable_sub_sq (hf : Frame f) (hg : Frame g) :
    Integrable (fun x => (f x - g x)^2) rays :=
  ((hf.memLp 2).sub (hg.memLp 2)).integrable_sq

lemma InBand.smul (h : InBand f I) (c : ℝ) : InBand (c • f) I :=
  h.transfer (Eventually.of_forall fun _ hx => by simp [hx])

lemma Frame.smul (h : Frame f) {c : ℝ} (hc : 0 ≤ c) : Frame (c • f) := by
  obtain ⟨_,_,hi⟩ := h.support
  exact ⟨h.reg.const_smul _,h.nonneg.mono (fun _ hx => mul_nonneg hc hx),_,_,hi.smul c⟩

lemma Mask.smul (h : Mask f I) {c : ℝ} (hc : 0 ≤ c) : Mask (c • f) I :=
  ⟨h.toFrame.smul hc,h.band.smul c⟩

lemma TopLE.smul (h : TopLE f t) {c : ℝ} (hc : 0 ≤ c) : TopLE (c • f) (c*t) :=
  h.mono fun _ hx => mul_le_mul_of_nonneg_left hx hc

lemma EnergyLE.smul (h : EnergyLE f t) {c : ℝ} (hc : 0 ≤ c) : EnergyLE (c • f) (c*t) := by
  filter_upwards [h] with x hx
  rw [Pi.smul_apply,smul_eq_mul,mul_left_comm]
  exact mul_le_mul_of_nonneg_left hx hc

lemma InBand.add (h : InBand f I) (k : InBand g I) : InBand (f + g) I := by
  filter_upwards [h,k] with x hx kx
  contrapose!
  intro e
  rw [Pi.add_apply,not_ne_iff.mp (mt hx e),not_ne_iff.mp (mt kx e),zero_add]

lemma Frame.add (h : Frame f) (k : Frame g) : Frame (f + g) := by
  obtain ⟨_,_,hi,hj⟩ := h.pairBand k
  exact ⟨h.reg.add k.reg,(h.nonneg.and k.nonneg).mono (fun _ hx => add_nonneg hx.1 hx.2),
    _,_,hi.add hj⟩

lemma Mask.add (h : Mask f I) (k : Mask g I) : Mask (f + g) I :=
  ⟨h.toFrame.add k.toFrame,h.band.add k.band⟩

lemma Mask.inf (h : Mask f I) (k : Frame g) : Mask (f ⊓ g) I :=
  ⟨h.toFrame.inf k,h.band.weaken (h.toFrame.inf k).nonneg
    (Eventually.of_forall fun _ => inf_le_left)⟩

lemma TopLE.add (h : TopLE f t) (k : TopLE g u) : TopLE (f + g) (t + u) :=
  (h.and k).mono fun _ hx => add_le_add hx.1 hx.2

lemma EnergyLE.add (h : EnergyLE f t) (k : EnergyLE g u) : EnergyLE (f + g) (t + u) :=
  (h.and k).mono fun _ hx => (mul_add ..).trans_le (add_le_add hx.1 hx.2)

/-! ## Slabs -/

lemma qm_fst : Measure.QuasiMeasurePreserving Prod.fst rays ω :=
  Measure.quasiMeasurePreserving_fst

lemma qm_snd : Measure.QuasiMeasurePreserving Prod.snd rays volume :=
  Measure.quasiMeasurePreserving_snd

/-- Angular temperature p on radial interval I. -/
def slab (I : Set ℝ) (p : Angle → ℝ) : Image :=
  (univ ×ˢ I).indicator fun x => p x.1

@[simp]
lemma slab_of_mem (p : Angle → ℝ) {x : Xi} (h : x.2 ∈ I) :
    slab I p x = p x.1 :=
  indicator_of_mem (show x ∈ univ ×ˢ I from ⟨trivial,h⟩) _

@[simp]
lemma slab_of_notMem (p : Angle → ℝ) {x : Xi} (h : x.2 ∉ I) :
    slab I p x = 0 :=
  indicator_of_notMem (show x ∉ univ ×ˢ I from fun e => h e.2) _

variable {p q : Angle → ℝ}

lemma inBand_slab (I) (p) : InBand (slab I p) I :=
  Eventually.of_forall fun _ hx => by_contra fun e => hx (slab_of_notMem _ e)

lemma slab_nonneg (I) (hp : ∀ᵐ a ∂ω, 0 ≤ p a) : ∀ᵐ x ∂rays, 0 ≤ slab I p x := by
  filter_upwards [qm_fst.ae hp] with x hx
  by_cases e : x.2 ∈ I
  · rwa [slab_of_mem _ e]
  · rw [slab_of_notMem _ e]

lemma topLE_slab (I) (ht : 0 ≤ t) (hp : ∀ᵐ a ∂ω, p a ≤ t) : TopLE (slab I p) t := by
  filter_upwards [qm_fst.ae hp] with x hx
  by_cases e : x.2 ∈ I
  · rwa [slab_of_mem _ e]
  · rwa [slab_of_notMem _ e]

lemma slab_congr (hi : I =ᵐ[volume] J) (he : p =ᵐ[ω] q) :
    slab I p =ᵐ[rays] slab J q := by
  filter_upwards [qm_fst.ae he,qm_snd.ae hi] with x hx hi
  have e : x.2 ∈ I ↔ x.2 ∈ J := iff_of_eq hi
  by_cases h : x.2 ∈ I
  · rw [slab_of_mem _ h,slab_of_mem _ (e.mp h)]
    exact hx
  · rw [slab_of_notMem _ h,slab_of_notMem _ (mt e.mpr h)]

lemma mask_slab {w} (hi : Narrow w I) (hm : MeasurableSet I) (hr : MemLp p ⊤ ω)
    (hp : ∀ᵐ a ∂ω, 0 ≤ p a) : Mask (slab I p) I := by
  obtain ⟨t,ht,h⟩ := ae_le_of_memLp_top hr
  refine mask_of_topLE hi ?_ (slab_nonneg I hp)
    (topLE_slab I ht (h.mono fun _ hx => le_trans (le_abs_self _) hx)) (inBand_slab ..)
  exact (hr.aemeasurable.comp_quasiMeasurePreserving qm_fst).indicator
    (MeasurableSet.univ.prod hm)


lemma integral_slab (hp : MeasurableSet I) (p : Angle → ℝ) :
    ∫ x, slab I p x ∂rays = volume.real I * ∫ a, p a ∂ω := by
  rw [slab,rays,integral_indicator (MeasurableSet.univ.prod hp),mul_comm]
  simpa using setIntegral_prod_mul (μ := ω) (ν := volume) p (fun _ => 1) univ I

lemma InBand.of_ae (h : InBand f I) (he : I ≤ᵐ[volume] J) : InBand f J :=
  (h.and (qm_snd.ae he)).mono fun _ hx n => hx.2 (hx.1 n)

lemma Mask.of_ae (h : Mask f I) (he : I ≤ᵐ[volume] J) : Mask f J :=
  ⟨h.toFrame,h.band.of_ae he⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
