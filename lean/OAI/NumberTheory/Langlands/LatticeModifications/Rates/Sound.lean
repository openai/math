module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Signal
public import OAI.NumberTheory.Langlands.LatticeModifications.Fat
import OAI.NumberTheory.Langlands.LatticeModifications.RatesFocus
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Ink.InkZoom

/-!
# Transmitting detector readiness from bandwidth estimates
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Compression Speed Real Filter

variable {F : Type} [Field F] [NumberField F]

private lemma lg_lim : Tendsto Micro.lg (comap Micro.M atTop) atTop :=
  tendsto_log_atTop.comp tendsto_comap

private lemma ever_cube (C : ℝ) :
    ∀ᶠ m in comap Micro.M atTop, C ≤ m.lg ^ 3 :=
  ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp lg_lim).eventually
    (eventually_ge_atTop C)

public lemma eventually_fits (t : Tuner) (ι : Type) [Fintype ι] :
    ∀ᶠ m in comap Micro.M atTop, t.Fits m ι := by
  filter_upwards [((tendsto_pow_atTop (by decide : 98 ≠ 0)).comp lg_lim).eventually
    (eventually_ge_atTop ((t.width ι).C / log 2))] with m hm
  unfold Tuner.Fits
  have hp : 0 < log 2 := by positivity
  rw [← le_log_iff_exp_le (by positivity), log_pow]
  calc
    _ ≤ (m.lg^98 * log 2) * m.lg ^ 102 :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mp hm) (by positivity)
    _ = m.lg ^ 200 * log 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) hp.le

public lemma eventually_clear [FatAPI] (t : Tuner) (S : FieldSetup F) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ k₀ : ℝ,
      ∀ᶠ m in comap Micro.M atTop, ∀ (l) (r : S.chassis.Row m l),
        S.chassis.kick m l r = 0 → S.chassis.smooth t m l r = none →
        ∀ σ, 0 < σ → σ ≤ m.bandwidth →
          S.chassis.blur m l r = (fun _ => σ) →
          ClearTone m L (max k₀ m.coarse) (σ / m.bandwidth) (S.chassis.msg t m l r) := by
  obtain ⟨b,hb,hr⟩ := FatAPI.ripe_msg S.chassis t
  let f (i) := (t.width (S.Idx i)).C + 1
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  refine ⟨max (1/b) (f i), ?_⟩
  intro L hL k₀
  filter_upwards [hr, eventually_all.mpr (fun i ↦ eventually_fits t (S.Idx i)),
    ever_cube (1/b), ever_cube (k₀/b)] with m h H h1 h2
  intro l r hk hs σ hσ hle hblur
  have hp := m.bandwidth_pos
  refine ⟨⟨by positivity, (div_le_one hp).mpr hle⟩, ?_, hs, b*m.bandwidth,
    ?_, h l r, fun j => ?_⟩
  · exact (Chassis.focus t (H (S.chassis.summand m l r)) hk hσ hblur).mono
      ((hi _ (Finset.mem_univ _)).trans (le_trans (le_max_right ..) hL))
  · apply max_le
    · rw [← div_le_iff₀' hb]
      exact h2.trans (by unfold Micro.bandwidth; linarith [add_one_le_exp (m.lg^3)])
    · unfold Micro.coarse
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ hb] at h1
      linear_combination m.bandwidth * h1
  · change S.chassis.blur _ _ _ j ≤ _
    rw [hblur, ← mul_assoc, mul_assoc (L*b), mul_div_cancel₀ _ hp.ne']
    exact le_mul_of_one_le_left hσ.le ((div_le_iff₀ hb).mp ((le_max_left ..).trans hL))

public lemma eventually_resonant [ShellAPI] :
    ∀ᶠ m in comap Micro.M atTop, Resonant m := by
  have h : Tendsto Micro.soot (comap Micro.M atTop) (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_pow_atTop (by decide)).comp lg_lim)
  filter_upwards [ShellAPI.fire, h.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/3))]
    with m h (hs : m.soot < 1/3)
  exact ⟨h, by linarith⟩

/-- Enough bandwidth on heated messages, on the scale of their nominal widths. -/
@[expose] public def InkRange (t : Tuner) (ι : Type) [Fintype ι] : Prop :=
  ∃ c > (0:ℝ), ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, k ≤ s ^ (0.25:ℝ) →
    RipeAt (Ink.zoom s) (c * Ink.width s k) (Ink.msg t ι s k)

private lemma wide (c k₀ : ℝ) (hp : 0 < c) :
    ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, max k₀ (body s) ≤ c * Ink.width s k := by
  filter_upwards [eventually_ge_atTop 1,
    eventually_ge_atTop (2*(log 2 - log c)),
    eventually_ge_atTop (log 2 + k₀/c),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 0.95)).eventually
      (eventually_ge_atTop 2)] with s hs h h' (h'' : 2 ≤ s ^ (0.95:ℝ)) k
  have hw := Ink.log_width_low s k
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs
  have p := mul_le_mul_of_nonneg_left h'' (Real.rpow_nonneg hs0.le (0.05:ℝ))
  rw [← Real.rpow_add hs0, show (0.05:ℝ) + 0.95 = 1 by norm_num, Real.rpow_one] at p
  have hp' := Ink.width_pos s k
  apply max_le
  · rw [← div_le_iff₀' hp]
    linarith [log_le_sub_one_of_pos hp']
  · unfold body pot
    rw [← Real.le_log_iff_exp_le (mul_pos hp hp'), Real.log_mul hp.ne' hp'.ne']
    linarith

private lemma ink_clear (t : Tuner) (ι : Type) [Fintype ι] (h : InkRange t ι) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, ∀ k₀, ∀ᶠ s : ℝ in atTop, ∀ k : ℕ, k ≤ s ^ (0.25:ℝ) →
      ClearTone (Ink.zoom s) L (max k₀ (body s)) (Ink.resolution s k)
        (Ink.msg t ι s k) := by
  obtain ⟨c,hc,h⟩ := h
  refine ⟨max (1/c) ((t.width ι).C+1), ?_⟩
  intro L hL k₀
  filter_upwards [eventually_ge_atTop 1,h,wide c k₀ hc] with s hs h hw k hk
  have hr := Ink.resolution_pos s k
  refine ⟨⟨hr.le, ?_⟩, (Ink.focus ι t hs k).mono ((le_max_right ..).trans hL), rfl,
    c * Ink.width s k, hw k, h k hk, ?_⟩
  · rw [← log_le_log_iff hr one_pos, log_one]
    linarith [Ink.log_resolution_high hs k]
  · intro i
    have hw' := Ink.width_pos s k
    change Ink.resolution s k * Ink.width s k ≤ _
    linear_combination Ink.resolution s k * Ink.width s k *
      ((div_le_iff₀ hc).mp ((le_max_left ..).trans hL))

private lemma dyad_le_bandwidth (m : Micro) {x} (hx : 0 ≤ x) :
    dyad (-x) ≤ m.bandwidth := by
  unfold Micro.bandwidth
  rw [← log_le_log_iff (by positivity) (by positivity), log_exp]
  exact (log_dyad_le _).trans ((neg_nonpos.mpr hx).trans (by positivity))

public theorem sound [FatAPI] [ShellAPI]
    (S : FieldSetup F) (t : Tuner) (h : ∀ i, InkRange t (S.Idx i)) :
    ∃ L, Sound S t L := by
  obtain ⟨L₀,h₀⟩ := eventually_clear t S
  choose f hf using fun i ↦ ink_clear t _ (h i)
  obtain ⟨i, -, hi⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
  let L := max L₀ (max (f i) 1)
  have hL j : f j ≤ L :=
    (hi j (Finset.mem_univ _)).trans ((le_max_left ..).trans (le_max_right ..))
  refine ⟨L, by unfold L; positivity, ?_, ?_⟩
  · intro k₀
    filter_upwards [eventually_resonant, h₀ L (le_max_left ..) k₀] with m hm h₀
    intro w R k
    refine ⟨hm, fun j => ?_⟩
    refine h₀ (some (w.worker (k.leaf j))) (k.row j) rfl rfl
      (if k.finer j then m.finerBlur else m.ordinaryBlur) ?_ ?_ rfl
    · split <;> positivity
    · split <;> apply dyad_le_bandwidth <;> positivity
  · intro k₀
    filter_upwards [(tendsto_comap_iff.mpr Ink.tendsto_zoom_M).eventually eventually_resonant,
      eventually_all.mpr (fun j => hf j L (hL j) k₀)] with s hs h
    intro K A y hy
    exact ⟨hs, fun j => h (y.R.summand j.1) _ (hy j)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
