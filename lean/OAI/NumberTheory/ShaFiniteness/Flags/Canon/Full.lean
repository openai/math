module

public import OAI.NumberTheory.ShaFiniteness.Flags.Canon.First
import Mathlib.Topology.Order.AtTopBotIxx

/-!
# Completeness of the first-moment flag space

Extract a pointwise limit a.e. Low regularity cost: taking the left
regularization directly from that domain, we get an exact antitone
left-continuous representative since lengths have countably many jumps.
-/

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.HeckeWeil.AR.ELat
open scoped ENNReal

namespace OAI.NumberTheory.ShaFiniteness.FrameFlags

universe u
variable {L : Type u} [RankLat L]

private theorem regularize (f : ℝ → L) {D : Set ℝ}
    (hd : ∀ᵐ t ∂volume, t ∈ D) (hf : AntitoneOn f D) :
    ∃ g, Antitone g ∧ (∀ t, ContinuousWithinAt g (Iic t) t) ∧ f =ᵐ[volume] g := by
  let g (t : ℝ) := ⨅ s ∈ D, ⨅ (_ : s < t), f s
  have hs {s t} (hd : s ∈ D) (hst : s < t) : g t ≤ f s :=
    iInf_le_of_le s (iInf_le_of_le hd (iInf_le _ hst))
  have hg : Antitone g :=
    fun _ _ h => le_iInf fun _ => le_iInf fun hd => le_iInf fun hst => hs hd (hst.trans_le h)
  refine ⟨g,hg,?_,?_⟩
  · intro t
    rw [← continuousWithinAt_Iio_iff_Iic, ContinuousWithinAt, ← map_coe_Iio_atTop,
      tendsto_map'_iff]
    refine tendsto_atTop_isGLB (fun _ _ h => hg h) ⟨?_, ?_⟩
    · rintro _ ⟨⟨s, hst⟩, rfl⟩; exact hg (le_of_lt hst)
    · intro b hb
      refine le_iInf fun s => le_iInf fun hd => le_iInf fun hst => ?_
      obtain ⟨u, hu, hut⟩ := exists_between hst
      exact (hb ⟨⟨u,hut⟩,rfl⟩).trans (hs hd hu)
  · have hae : ∀ᵐ t ∂volume, ContinuousAt (fun s => len (g s)) t :=
      (len_mono.comp_antitone hg).countable_not_continuousAt.measure_zero volume
    filter_upwards [hd, hae] with t ht hc
    have le : f t ≤ g t := le_iInf fun _ => le_iInf fun hd => le_iInf fun hst => hf hd ht hst.le
    refine eq_of_len_eq le (le_antisymm (len_mono le) ?_)
    exact le_of_tendsto (hc.continuousWithinAt (s := Ioi t))
      (eventually_nhdsWithin_of_forall fun _ h => len_mono (hs ht h))

private def delta (f g : ℝ → L) : ℝ≥0∞ := ∫⁻ t, edist (f t) (g t)

namespace First

private theorem measurable_ed {f g : ℝ → L} (hf : Antitone f) (hg : Antitone g) :
    Measurable (fun t => edist (f t) (g t)) := by
  simp_rw [edist_dist]
  exact (measurable_dist hf hg).ennreal_ofReal

private theorem delta_eq (x y : First L) : eD1 x y = delta x y := by
  rw [eD1, eGap_eq, eGap_eq,
      ← lintegral_add_left (measurable_gap x.anti y.anti).ennreal_ofReal]
  exact lintegral_congr fun _ => by
    rw [edist_dist, dist_eq_d1, d1, ENNReal.ofReal_add (gap_nonneg ..) (gap_nonneg ..)]

private theorem of_delta_lt (x : First L) {g : ℝ → L}
    (hg : Antitone g) (h : delta x g < ⊤) : Integrable (tailLen g) := by
  have hi : Integrable (fun t => dist (x t) (g t)) := by
    refine ⟨(measurable_dist x.anti hg).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => dist_nonneg)).mpr ?_⟩
    simpa [delta, edist_dist] using h
  refine (hi.add x.int.abs).mono' (measurable_tail hg).aestronglyMeasurable
    (Eventually.of_forall fun t => ?_)
  simp only [Real.norm_eq_abs, tail_abs, Pi.add_apply]
  rw [dist_comm (x t) (g t)]
  exact dist_triangle ..

theorem full1 : Full1 (First L) := by
  intro x hx
  obtain ⟨r,hr,hr'⟩ := ENNReal.exists_pos_sum_of_countable (ε := ⊤) (by simp) ℕ
  simp_rw [delta_eq] at hx
  have he (n) : ∀ᶠ k : ℕ in atTop, ∀ l ≥ k, delta (x k) (x l) ≤ r n := by
    obtain ⟨a,h⟩ := eventually_atTop_prod_self.mp
      ((ENNReal.tendsto_nhds_zero.mp hx) _ (ENNReal.coe_pos.mpr (hr n)))
    exact (eventually_ge_atTop a).mono fun k hk l hl => h k l hk (hk.trans hl)
  obtain ⟨p,hp,hp'⟩ := extraction_forall_of_eventually he
  let f t := limUnder atTop fun n => x (p n) t
  have hae : ∀ᵐ t ∂volume, Tendsto (fun n => x (p n) t) atTop (𝓝 (f t)) := by
    let d (n : ℕ) (t : ℝ) := edist (x (p n) t) (x (p (n+1)) t)
    have hm (n) : Measurable (d n) := measurable_ed (x _).anti (x _).anti
    have hi : ∀ᵐ t ∂volume, (∑' n, d n t) < ⊤ := by
      apply ae_lt_top (Measurable.tsum hm)
      rw [lintegral_tsum (fun n => (hm n).aemeasurable)]
      exact (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n =>
        hp' n _ (hp.monotone n.le_succ)) hr').ne
    filter_upwards [hi] with t ht
    have hc : CauchySeq (fun n => x (p n) t) :=
      cauchySeq_of_edist_le_of_tsum_ne_top (fun n => d n t) (fun _ => le_rfl) ht.ne
    obtain ⟨a,ha⟩ := cauchySeq_tendsto_of_complete hc
    unfold f
    rwa [ha.limUnder_eq]
  obtain ⟨g,hg,hleft,heq⟩ := regularize f (D := {t | Tendsto _ atTop (𝓝 (f t))}) hae
    (fun _ hs _ ht h => le_of_tendsto_of_tendsto ht hs
      (Eventually.of_forall fun n => (x (p n)).anti h))
  have ht : Tendsto (fun n => delta (x n) g) atTop (𝓝 0) := by
    refine ENNReal.tendsto_nhds_zero.mpr fun ε hε => ?_
    obtain ⟨a,h⟩ := eventually_atTop_prod_self.mp (ENNReal.tendsto_nhds_zero.mp hx ε hε)
    filter_upwards [eventually_ge_atTop a] with n hn
    calc delta (x n) g = ∫⁻ t, liminf (fun k => edist (x n t) (x (p k) t)) atTop := by
          apply lintegral_congr_ae
          filter_upwards [hae, heq] with t ht heq
          rw [heq] at ht
          exact (tendsto_const_nhds.edist ht).liminf_eq.symm
      _ ≤ liminf (fun k => delta (x n) (x (p k))) atTop :=
        lintegral_liminf_le (fun k => measurable_ed (x n).anti (x (p k)).anti)
      _ ≤ ε := liminf_le_of_frequently_le
        ((eventually_ge_atTop a).mono fun k hk => h _ _ hn (hk.trans (hp.id_le _))).frequently
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ⊤ by simp))).exists
  refine ⟨⟨g,hg,hleft,of_delta_lt (x n) hg hn⟩, ?_⟩
  simp_rw [delta_eq]; exact ht

instance [ExtendedAPI.{u}] : Full (First L) := full_of_full1 full1

end First
end OAI.NumberTheory.ShaFiniteness.FrameFlags
