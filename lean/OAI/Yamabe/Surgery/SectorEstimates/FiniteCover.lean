module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace OAI

/-!
# Selecting finite representatives in rectangular bins
-/

noncomputable section
open Set Filter
open scoped Topology

namespace Yamabe.Surgery.SectorEstimates

private def bin (y : ℝ) : ℕ := ⌊-2 * Real.log y⌋₊

private lemma bin_le {L y : ℝ} (hl : Real.exp (-L) ≤ y) : bin y ≤ ⌊2*L⌋₊ := by
  apply Nat.floor_mono
  have h := Real.log_le_log (Real.exp_pos _) hl
  rw [Real.log_exp] at h
  linarith

private lemma le_twice {y z : ℝ} (hy : y ∈ Ioc (0:ℝ) 1) (hz : z ∈ Ioc (0:ℝ) 1)
    (h : bin y = bin z) : y ≤ 2*z := by
  have low : (bin y : ℝ) ≤ -2 * Real.log y :=
    Nat.floor_le (mul_nonneg_of_nonpos_of_nonpos (by norm_num) (Real.log_nonpos hy.1.le hy.2))
  have high : -2 * Real.log z < (bin z : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [h] at low
  have hlog : Real.log y + -0.5 ≤ Real.log z := by linarith
  have hmul : y * 0.5 ≤ z := calc
    _ ≤ y * Real.exp (-0.5) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-0.5)]) hy.1.le
    _ ≤ z := by
      simpa [Real.exp_add, Real.exp_log hy.1, Real.exp_log hz.1] using Real.exp_le_exp.mpr hlog
  linarith

private lemma choose_reps {α β : Type} (key : α → β) (keys : Finset β)
    (hk : ∀ a, key a ∈ keys)
    (w : α → ℝ) (hw : ∀ a, w a ∈ Ioc (0:ℝ) 1) :
    ∃ reps : Finset α, reps.card ≤ keys.card ∧
      ∀ a, ∃ b ∈ reps, key b = key a ∧ w a ≤ 2*w b := by
  classical
  let keys' := keys.filter (· ∈ Set.range key)
  have hmax (i : {i // i ∈ keys'}) :
      ∃ b, key b = i.1 ∧ ∀ a, key a = i.1 → w a ≤ 2*w b := by
    let values := w '' {a | key a = i.1}
    have hb : BddAbove values := by
      refine ⟨1, ?_⟩
      rintro _ ⟨a, _, rfl⟩
      exact (hw a).2
    obtain ⟨a, ha⟩ := (Finset.mem_filter.mp i.2).2
    have hmem : w a ∈ values := ⟨a,ha,rfl⟩
    have hpos : 0 < sSup values := lt_of_lt_of_le (hw a).1 (le_csSup hb hmem)
    obtain ⟨_, ⟨b, he, rfl⟩, hb'⟩ :=
      exists_lt_of_lt_csSup ⟨_,hmem⟩ (half_lt_self hpos)
    exact ⟨b, he, fun a ha ↦ (le_csSup hb ⟨a,ha,rfl⟩).trans (by linarith)⟩
  choose f hf hfw using hmax
  refine ⟨keys'.attach.image f, ?_, ?_⟩
  · apply Finset.card_image_le.trans
    rw [Finset.card_attach]
    exact Finset.card_le_card (Finset.filter_subset ..)
  · intro a
    have ha : key a ∈ keys' := Finset.mem_filter.mpr ⟨hk a, a, rfl⟩
    exact ⟨f ⟨_,ha⟩, Finset.mem_image_of_mem _ (Finset.mem_attach ..), hf ⟨_,ha⟩,
      hfw ⟨_,ha⟩ a rfl⟩

/-- Given possibly infinitely many rectangular witnesses (type `α`),
select finitely many that cover them all up to scale factor 2. The height
can vary down to an exponential scale. -/
public lemma select_rectangles {α ι : Type} [Fintype ι]
    {L : ℝ} (hL : 0 ≤ L)
    (idx : α → ι) (w y : α → ℝ)
    (hw : ∀ a, w a ∈ Ioc (0:ℝ) 1)
    (hy : ∀ a, y a ∈ Icc (Real.exp (-L)) 1) :
    ∃ reps : Finset α,
      (reps.card : ℝ) ≤ (Fintype.card ι : ℝ) * (2*L + 1) ∧
      ∀ a, ∃ b ∈ reps, idx b = idx a ∧ w a ≤ 2*w b ∧ y a ∈ Icc (y b/2) (2*y b) := by
  obtain ⟨reps, hcard, hcov⟩ := choose_reps (fun a ↦ (idx a, bin (y a)))
    (Finset.univ ×ˢ Finset.range (⌊2*L⌋₊ + 1))
    (fun a ↦ Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr
      (Nat.lt_succ_of_le (bin_le (hy a).1))⟩)
    w hw
  refine ⟨reps, ?_, ?_⟩
  · rw [Finset.card_product, Finset.card_range, Finset.card_univ] at hcard
    refine (Nat.cast_le (α := ℝ)).mpr hcard |>.trans ?_
    push_cast
    gcongr
    exact Nat.floor_le (by positivity)
  · intro a
    obtain ⟨b,hb,h,hwb⟩ := hcov a
    obtain ⟨hi,hyb⟩ := Prod.mk.inj h
    have hy' (c) : y c ∈ Ioc (0:ℝ) 1 :=
      ⟨lt_of_lt_of_le (Real.exp_pos _) (hy c).1, (hy c).2⟩
    exact ⟨b,hb,hi,hwb,by linarith [le_twice (hy' b) (hy' a) hyb],
      le_twice (hy' a) (hy' b) hyb.symm⟩

/-- Absorb the loss of summing over bins into a slight exponential loss. -/
public lemma eventually_absorb_bins (k S : ℝ) {δ ε : ℝ} (hδε : ε < δ) :
    ∀ᶠ R in atTop,
      k * (2 * (S * R) + 1) * Real.exp (-δ * R) ≤ Real.exp (-ε * R) := by
  have hp : 0 < δ - ε := sub_pos.mpr hδε
  have hf : Tendsto (fun R : ℝ ↦ (δ - ε) * R) atTop atTop :=
    tendsto_id.const_mul_atTop hp
  have h0 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0).comp hf).const_mul k
  have h1 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp hf).const_mul
    (k * 2 * S / (δ - ε))
  have hall : Tendsto
      (fun R ↦ k * (2 * (S * R) + 1) * Real.exp (-((δ-ε)*R))) atTop (𝓝 0) := by
    have ht := h1.add h0
    simp only [Function.comp_def, mul_zero, zero_add, pow_one, pow_zero, one_mul] at ht
    refine ht.congr ?_
    intro R
    field_simp
  filter_upwards [hall.eventually (ge_mem_nhds zero_lt_one)] with R hR
  calc
    _ = k * (2 * (S * R) + 1) * Real.exp (-((δ-ε)*R)) * Real.exp (-ε * R) := by
      rw [mul_assoc (k * _), ← Real.exp_add]
      congr 2
      ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le hR

end Yamabe.Surgery.SectorEstimates

end

end OAI
