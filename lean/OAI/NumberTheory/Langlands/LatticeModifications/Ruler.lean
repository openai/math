module
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Messages
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster

/-!
# The finite thermal speed

The scanner density uses a calibrated speed. We spell out its
asymptotic identification with MS speed computed at finite setup.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression EN Real Filter Topology

/-- A finite thermal speed (at rate 1), literally dividing
the one-step displacement by step size. -/
def ruler (H : Geo finiteKit) (s : Scale) (b : Box Unit) : ℝ :=
  let W := b.translate H (Calibration.smooth s) 1
  dist (W 0) (W 1) / s.η

namespace Ruler

/-- A concrete cutoff: period qσ, grid step σ/(dq). -/
def box (s : Scale) : Box Unit :=
  fun _ => ⟨s.q,s.d*s.q⟩

private theorem fair (s : Scale) : (Calibration.smooth s).Fair := by
  change Nat.card {v : Bool // v = true} = Nat.card {v : Bool // v = false}
  simp

private theorem supports (s : Scale) :
    (box s).Supports (some (Calibration.smooth s)) := by
  rintro t ht
  obtain rfl := Option.some.inj ht
  exact dvd_refl _

private theorem grid (s : Scale) :
    (box s).Good ((s.q.val : ℝ)⁻¹) := by
  intro
  have hd : (1 : ℝ) ≤ s.d.val := by exact_mod_cast s.d.pos
  have hq : (0 : ℝ) < s.q.val := by positivity
  simp [box,hq.ne',mul_left_comm ((s.q.val : ℝ)⁻¹),hd]

variable {I : Type*} {U : UFrame I} {m : I → Micro}

theorem smoothQ (h : BigMicro U m) :
    Tendsto (fun i => ((m i).smoothQ.val : ℝ)) U.f atTop :=
  tendsto_atTop_mono (fun i =>
    (m i).lg_le_log_smoothQ.trans (Real.log_le_self (by positivity)))
    ((tendsto_pow_atTop (by decide : (11:ℕ) ≠ 0)).comp h.lg)

variable [ThermalAPI] {H : Geo finiteKit}

theorem estimate (h : Good H 1) (s : Scale) {b : Box Unit} {ε : ℝ}
    (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (hb : b.Good ε)
    (hs : b.Supports (some (Calibration.smooth s))) :
    |ruler H s b - speed H 1 s| ≤
      thermalC * (ε ^ (1 / 16 : ℝ) + (s.q.val : ℝ)⁻¹) * s.d.val := by
  have e := h.thermal.step b _ (fair s) hs h0 h1 hb zero_le_one 0 1
  have hz : 0 < s.η := by unfold Scale.η; positivity
  have hd : (s.d.val : ℝ) * s.η = (s.q.val : ℝ)⁻¹ := by
    unfold Scale.η
    field_simp
  simp only [show (Calibration.smooth s).scale = s by rfl, Scale.step,
    sub_zero, Int.cast_one, sqrt_one, mul_one, abs_of_pos hz, hd] at e
  simp only [ruler]
  rw [div_sub' hz.ne', mul_comm s.η, abs_div, abs_of_pos hz, div_le_iff₀ hz]
  exact e

theorem close (h : Good H 1) (t : Tuner) (hm : BigMicro U m)
    {ε : I → ℝ} (hε : Tendsto ε U.f (𝓝 0))
    {b : I → Box Unit}
    (hb : ∀ᶠ i in U.f, 0 ≤ ε i ∧ (b i).Good (ε i) ∧
      (b i).Supports (some (Calibration.smooth (t.scale (m i))))) :
    Tendsto (fun i =>
      ruler H (t.scale (m i)) (b i) - speed H 1 (t.scale (m i))) U.f (𝓝 0) := by
  have he := hε.rpow_const (Or.inr (by norm_num : (0:ℝ) ≤ 1/16))
  rw [zero_rpow (by norm_num)] at he
  have hz := ((he.add (smoothQ hm).inv_tendsto_atTop).const_mul thermalC).mul_const
    (t.d.val : ℝ)
  rw [add_zero, mul_zero, zero_mul] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hb,hε.eventually (ge_mem_nhds zero_lt_one)] with i hi hle
  exact estimate h _ hi.1 hle hi.2.1 hi.2.2

theorem close_box (h : Good H 1) (t : Tuner) (hm : BigMicro U m) :
    Tendsto (fun i => ruler H (t.scale (m i)) (box (t.scale (m i))) -
      speed H 1 (t.scale (m i))) U.f (𝓝 0) :=
  close h t hm (smoothQ hm).inv_tendsto_atTop
    (Eventually.of_forall fun _ => ⟨inv_nonneg.mpr (Nat.cast_nonneg _), grid _, supports _⟩)

end Ruler
end OAI.NumberTheory.Langlands.LatticeModifications
