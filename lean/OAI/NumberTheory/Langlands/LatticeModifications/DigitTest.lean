module

public import OAI.NumberTheory.Langlands.LatticeModifications.TagsStandard

import OAI.NumberTheory.Langlands.WittFrobenius

/-! # First-digit test for comparing tags -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands Langlands

open Tags _root_.WittVector Langlands.WittVector

variable {p : ℕ} [Fact p.Prime]
  {K : Type} [NormedCommRing K] [IsUltrametricDist K] [NormOneClass K]
  [NormPowClass K] [CharP K p] [PerfectRing K p]

private lemma log_pos : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))

private lemma rad (s : ℝ) : pRad p (s / Real.log p) = Real.exp (-s) := by
  have hp : (0:ℝ) < p := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  rw [pRad,Real.rpow_def_of_pos hp,mul_neg,mul_div_cancel₀ _ log_pos.ne']

local notation "J" => integralDepth p K

lemma Tags.mem_integralDepth_iff {s} {x} :
    x ∈ J s ↔ ∀ i, ‖x.digit i‖ ≤ Real.exp (-s) := by
  simp [integralDepth,Witt.mem_bracket,Deep,rad]

lemma Tags.constantCoeff_bound {s} {x} (hx : x ∈ J s) :
    ‖constantCoeff x‖ ≤ Real.exp (-s) := by
  have := Tags.mem_integralDepth_iff.mp hx 0
  rw [digit_zero_eq] at this
  exact this

lemma Tags.teich_integralDepth {s : ℝ} {x : unitBall K} :
    teichmuller p x ∈ J s ↔ ‖x‖ ≤ Real.exp (-s) := by
  rw [integralDepth,Witt.teichmuller_mem_bracket,Deep,rad]

lemma Tags.intDepth_anti : Antitone J :=
  fun _ _ h => Witt.bracket_anti (div_le_div_of_nonneg_right h log_pos.le)

lemma Tags.intDepth_mul {s s'} {x y} (hx : x ∈ J s) (hy : y ∈ J s') :
    x * y ∈ J (s + s') := by
  rw [integralDepth,add_div]
  exact Witt.mul_mem_bracket hx hy

lemma Tag.digit_test (t : Tag p K) {s s'} (hs : s ≤ s')
    (hd : t.α - p ∈ J (s' - s)) {x} (hx : x ∈ J s) :
    x ∈ J s' ⊔ Ideal.span {t.α} ↔ ‖constantCoeff x‖ ≤ Real.exp (-s') := by
  have step {z} (hz : z ∈ J s) : t.α * z - p * z ∈ J s' := by
    simpa only [sub_add_cancel,sub_mul] using intDepth_mul hd hz
  constructor
  · intro h
    obtain ⟨y,hy,a,ha,hx'⟩ := Submodule.mem_sup.mp h
    obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hz : t.α * z ∈ J s := by
      simpa only [← hx',add_sub_cancel_left] using sub_mem hx (intDepth_anti hs hy)
    rw [← comap_depth,Ideal.mem_comap,map_mul,
      Ideal.unit_mul_mem_iff_mem _ t.unit,← Ideal.mem_comap,comap_depth] at hz
    have hxz : x - p*z ∈ J s' := by rw [← hx',add_sub_assoc]; exact add_mem hy (step hz)
    have hp0 : (p : unitBall K) = 0 := CharP.cast_eq_zero _ _
    have := constantCoeff_bound hxz
    rw [map_sub,map_mul,map_natCast,hp0,zero_mul,sub_zero] at this
    exact this
  · intro h
    let a := teichmuller p (constantCoeff x)
    have ha : a ∈ J s' := teich_integralDepth.mpr h
    have hv : (p : WittVector p (unitBall K)) ∣ x - a := by
      simpa [digit_zero_eq] using! dvd_sub_sum x 1
    obtain ⟨z,hz⟩ := hv
    have hz' : z ∈ J s :=
      Witt.p_mul_mem_bracket.mp (hz ▸ sub_mem hx (intDepth_anti hs ha))
    have : x - t.α * z ∈ J s' := by
      rw [sub_eq_iff_eq_add.mp hz, add_comm, add_sub_assoc, ← neg_sub (t.α*z), ← sub_eq_add_neg]
      exact sub_mem ha (step hz')
    exact Submodule.mem_sup.mpr
      ⟨_, this, t.α*z, Ideal.mem_span_singleton.mpr ⟨_,rfl⟩, sub_add_cancel ..⟩

end OAI.NumberTheory.Langlands.LatticeModifications
