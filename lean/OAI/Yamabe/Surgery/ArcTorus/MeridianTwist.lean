module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Topology.Instances.AddCircle.Real
public import OAI.Yamabe.Surgery.ArcTorus.TubeParametrization

namespace OAI

public section

open Set Filter Topology
open scoped ContDiff
noncomputable section

namespace Yamabe.Surgery.ArcTorus.MeridianTwist

/-! Arc torus surgery scalar functions. The unit twist `gain` runs from 0 to 1,
with `p d gain` admitting the compact primitive `phase`. The punctured-meridian
angle `wind` collapses that twist onto a cone near the origin. -/

private def potential (w : ℝ) (p : ℝ) : ℝ :=
  p * Real.smoothTransition (32 * p / w)

def gain (w : ℝ) : ℝ → ℝ := deriv (potential w)

def phase (w p : ℝ) : ℝ := p * gain w p - potential w p

variable {w p u : ℝ}

private theorem potential_smooth (w : ℝ) : ContDiff ℝ ∞ (potential w) :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

theorem smooth_gain (w : ℝ) : ContDiff ℝ ∞ (gain w) :=
  ContDiff.deriv' (by simpa using potential_smooth w)

theorem smooth_phase (w : ℝ) : ContDiff ℝ ∞ (phase w) :=
  (contDiff_id.mul (smooth_gain w)).sub (potential_smooth w)

theorem deriv_phase (w p : ℝ) : deriv (phase w) p = p * deriv (gain w) p := by
  have h₁ := ((smooth_gain w).differentiable (by simp) p).hasDerivAt
  have h₂ : HasDerivAt (potential w) (gain w p) p :=
    ((potential_smooth w).differentiable (by simp) p).hasDerivAt
  change deriv ((fun x => x) * gain w - potential w) p = _
  simpa using (((hasDerivAt_id' p).mul h₁).sub h₂).deriv

private theorem tail (hw : 0 < w) (a : ℝ)
    (h : (p < 0 ∧ a = 0) ∨ (w / 32 < p ∧ a = 1)) :
    gain w p = a ∧ deriv (gain w) p = 0 ∧ phase w p = 0 := by
  have hPot : potential w =ᶠ[𝓝 p] fun q => q * a := by
    rcases h with ⟨hp, rfl⟩ | ⟨hp, rfl⟩
    · filter_upwards [gt_mem_nhds hp] with q hq
      rw [potential, Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
        (by linarith) hw.le)]
    · filter_upwards [lt_mem_nhds hp] with q hq
      rw [potential, Real.smoothTransition.one_of_one_le ((le_div_iff₀ hw).2 (by linarith))]
  have hGain : gain w =ᶠ[𝓝 p] fun _ => a := by
    filter_upwards [hPot.eventually_nhds] with q hq
    change potential w =ᶠ[𝓝 q] fun t => t * a at hq
    rw [gain, hq.deriv_eq]
    simp
  exact ⟨hGain.eq_of_nhds, by rw [hGain.deriv_eq, deriv_const], by
    rw [phase, hGain.eq_of_nhds, hPot.eq_of_nhds, sub_self]⟩

theorem gain_far (hw : 0 < w) (hp : w / 16 ≤ |p|) :
    (gain w p : UnitAddCircle) = 0 ∧ deriv (gain w) p = 0 ∧ phase w p = 0 := by
  rcases le_abs.mp hp with hp | hp
  · obtain ⟨h, h'⟩ := tail (p := p) hw 1 (.inr ⟨by linarith, rfl⟩)
    exact ⟨by rw [h, AddCircle.coe_period], h'⟩
  · obtain ⟨h, h'⟩ := tail (p := p) hw 0 (.inl ⟨by linarith, rfl⟩)
    exact ⟨by rw [h, AddCircle.coe_zero], h'⟩

private def mag (w u : ℝ) : ℝ :=
  1 + Real.smoothTransition (2 - 4 * u / w) * w / u

/-- Real lift of the twist angle. Cut locus `p=0,u≤0`. -/
def wind (w p u : ℝ) : ℝ :=
  if 0 < u then gain w (mag w u * p) else if 0 < p then 1 else 0

theorem wind_of_nonpos (w p : ℝ) (hu : u ≤ 0) :
    wind w p u = if 0 < p then 1 else 0 :=
  ite_eq_right (not_lt.mpr hu)

private theorem mag_est (hw : 0 < w) (hu : 0 < u) :
    1 ≤ mag w u ∧ w / 16 ≤ mag w u * u := by
  have h : 1 ≤ mag w u :=
    le_add_of_nonneg_right (div_nonneg (mul_nonneg (Real.smoothTransition.nonneg _) hw.le) hu.le)
  refine ⟨h, ?_⟩
  rcases le_total (w / 16) u with h' | h'
  · exact h'.trans (le_mul_of_one_le_left hu.le h)
  · have : 1 ≤ 2 - 4 * u / w := by
      rw [le_sub_comm]
      exact (div_le_iff₀ hw).2 (by linarith)
    rw [mag, Real.smoothTransition.one_of_one_le this, add_mul, div_mul_cancel₀ _ hu.ne']
    linarith

theorem wind_side (hw : 0 < w) (hp : u ≤ |p| ∨ w / 16 ≤ |p|) :
    wind w p u = if 0 < p then 1 else 0 := by
  rcases le_or_gt u 0 with hu | hu
  · exact wind_of_nonpos w p hu
  obtain ⟨h, h'⟩ := mag_est hw hu
  have h0 := zero_le_one.trans h
  have hp' : w / 16 ≤ mag w u * |p| := by
    rcases hp with hp | hp
    · exact h'.trans (mul_le_mul_of_nonneg_left hp h0)
    · exact hp.trans (le_mul_of_one_le_left (abs_nonneg _) h)
  rw [wind, ite_eq_left hu]
  split
  next h =>
    rw [abs_of_pos h] at hp'
    exact (tail hw 1 (.inr ⟨by linarith, rfl⟩)).1
  next h =>
    rw [abs_of_nonpos (not_lt.mp h), mul_neg] at hp'
    exact (tail hw 0 (.inl ⟨by linarith, rfl⟩)).1

theorem wind_zero (hw : 0 < w) (hp : u ≤ |p| ∨ w / 16 ≤ |p|) :
    (wind w p u : UnitAddCircle) = 0 := by
  rw [wind_side hw hp]
  split
  · exact AddCircle.coe_period _
  · exact AddCircle.coe_zero _

theorem wind_high (hw : 0 < w) (p : ℝ) (hu : w / 2 ≤ u) :
    wind w p u = gain w p := by
  have h : 2 - 4 * u / w ≤ 0 :=
    sub_nonpos.mpr ((le_div_iff₀ hw).mpr (by linarith))
  rw [wind, ite_eq_left (by linarith), mag, Real.smoothTransition.zero_of_nonpos h,
    zero_mul, zero_div, add_zero, one_mul]

private theorem wind_smoothAt (hw : 0 < w) {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∨ 0 < z.2) :
    ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => wind w x.1 x.2) z := by
  rcases lt_or_ge 0 z.2 with hu | hu
  · have h : ContDiffAt ℝ ∞ (fun x : ℝ × ℝ => gain w (mag w x.2 * x.1)) z := by
      refine (smooth_gain w).contDiffAt.comp _ (ContDiffAt.mul ?_ (by fun_prop))
      unfold mag
      exact contDiffAt_const.add (((Real.smoothTransition.contDiffAt.comp _
        (by fun_prop)).mul contDiffAt_const).div (by fun_prop) hu.ne')
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.eventually (lt_mem_nhds hu)] with x hx
    exact ite_eq_left hx
  · have hp := hz.resolve_right (not_lt.mpr hu)
    have hs : ∀ᶠ x : ℝ × ℝ in 𝓝 z, x.2 < |x.1| :=
      (isOpen_lt continuous_snd continuous_fst.abs).mem_nhds
        (hu.trans_lt (abs_pos.mpr hp))
    rcases hp.lt_or_gt with h | h
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hs, continuous_fst.continuousAt.eventually (gt_mem_nhds h)] with x hx hx'
      rw [wind_side hw (.inl hx.le), ite_eq_right (not_lt.mpr hx'.le)]
    · refine (contDiffAt_const (c := (1:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hs, continuous_fst.continuousAt.eventually (lt_mem_nhds h)] with x hx hx'
      rw [wind_side hw (.inl hx.le), ite_eq_left hx']

theorem wind_smooth (hw : 0 < w) :
    ContDiffOn ℝ ∞ (fun z : ℝ × ℝ => wind w z.1 z.2) {z | z.1 ≠ 0 ∨ 0 < z.2} :=
  fun _ hz => (wind_smoothAt hw hz).contDiffWithinAt

theorem wind_continuousAt (hw : 0 < w) {z : ℝ × ℝ} (hz : z.1 ≠ 0 ∨ 0 < z.2) :
    ContinuousAt (fun x : ℝ × ℝ => wind w x.1 x.2) z :=
  (wind_smoothAt hw hz).continuousAt

end Yamabe.Surgery.ArcTorus.MeridianTwist

end
end
end OAI

namespace OAI

public section
open Set Filter Topology
noncomputable section

namespace Yamabe.Surgery.ArcTorus.MeridianTwist

/-- Translate the longitude by a function of normal coordinates. -/
@[expose] def shift (a : ℝ → ℝ → UnitAddCircle) (z : Coord) : Coord :=
  ((z.1.1, z.1.2 + a z.1.1 z.2.1), z.2)

theorem shift_leftInverse (a : ℝ → ℝ → UnitAddCircle) :
    Function.LeftInverse (shift (-a)) (shift a) := by
  intro z
  simp [shift]

theorem shift_rightInverse (a : ℝ → ℝ → UnitAddCircle) :
    Function.RightInverse (shift (-a)) (shift a) := by
  intro z
  simp [shift]

theorem shift_bijOn (a : ℝ → ℝ → UnitAddCircle) (P : ℝ → ℝ → Prop) :
    BijOn (shift a) {z | P z.1.1 z.2.1} {z | P z.1.1 z.2.1} :=
  ⟨fun _ h => h, (shift_leftInverse a).injective.injOn,
    fun z hz => ⟨shift (-a) z, hz, shift_rightInverse a z⟩⟩

/-- Meridian twist, smooth off the axis. -/
@[expose] def twist (w : ℝ) : Coord → Coord :=
  shift (fun p u => wind w p u)

/-- Discontinuously turn on the unit twist across the cut u = v. -/
@[expose] def jump (w v : ℝ) : Coord → Coord :=
  shift (fun p u => if v < u then (gain w p : UnitAddCircle) else 0)

variable {w v : ℝ} {z : Coord}

theorem twist_bij (w : ℝ) : BijOn (twist w) (tubeDomain w) (tubeDomain w) :=
  shift_bijOn _ fun p u => |p| < w ∧ |u| < w

theorem jump_bij (w v : ℝ) : BijOn (jump w v) (tubeDomain w) (tubeDomain w) :=
  shift_bijOn _ fun p u => |p| < w ∧ |u| < w

theorem jump_of_le (w : ℝ) (hu : z.2.1 ≤ v) : jump w v z = z := by
  simp [jump, shift, not_lt.mpr hu]

theorem jump_above (w : ℝ) (hu : v < z.2.1) :
    jump w v =ᶠ[𝓝 z] shift (fun p _ => gain w p) := by
  filter_upwards [continuous_snd.fst.continuousAt.eventually (lt_mem_nhds hu)] with y hy
  change v < y.2.1 at hy
  simp [jump, shift, hy]

theorem jump_trivial (hw : 0 < w) (h : z.2.1 < v ∨ w / 16 < |z.1.1|) :
    jump w v =ᶠ[𝓝 z] id := by
  rcases h with h | h
  · filter_upwards [continuous_snd.fst.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact jump_of_le _ hy.le
  · filter_upwards [continuous_fst.fst.abs.continuousAt.eventually (lt_mem_nhds h)] with y hy
    simp [jump, shift, (gain_far hw hy.le).1]

private theorem twist_jump (hw : 0 < w) (hv : v ∈ Ioo 0 (w / 2))
    (h : z ∉ closedTubeDomain (w / 2)) :
    twist w z = jump w v z := by
  rcases lt_or_ge (w / 16) |z.1.1| with hp | hp
  · simp [twist, jump, shift, (gain_far hw hp.le).1, wind_zero hw (.inr hp.le)]
  · have hu : w / 2 < |z.2.1| := not_le.mp fun hu => h ⟨hp.trans (by linarith), hu⟩
    rcases lt_abs.mp hu with hu | hu
    · simp [twist, jump, shift, wind_high hw _ hu.le, hv.2.trans hu]
    · have hu0 : z.2.1 ≤ 0 := by linarith
      rw [jump_of_le _ (hu0.trans hv.1.le)]
      simp [twist, shift, wind_zero hw (.inl (hu0.trans (abs_nonneg z.1.1)))]

variable {X Y : Type}

private theorem match_extension {A : Type} {s : Set A} {e : A → X} (he : InjOn e s)
    {f g : A → A} (hf : BijOn f s s) (hg : BijOn g s s) :
    ∃ i : X ≃ X, (∀ z ∈ s, i (e (f z)) = e (g z)) ∧ ∀ x ∉ e '' s, i x = x := by
  classical
  let k : Equiv.Perm s := (hf.equiv f).symm.trans (hg.equiv g)
  let E : s ≃ e '' s := he.bijOn_image.equiv e
  refine ⟨k.extendDomain E, ?_, fun _ => k.extendDomain_apply_not_subtype E⟩
  intro z hz
  change k.extendDomain E ((E (hf.equiv f ⟨z, hz⟩) : X)) = _
  rw [Equiv.Perm.extendDomain_apply_image]
  dsimp only [k]
  rw [Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

/-- Extend the discontinuous jump identification across the complement. -/
theorem match_jump (hw : 0 < w) (hv : v ∈ Ioo 0 (w / 2))
    {e : Coord → X} (he : InjOn e (tubeDomain w)) (j : X ≃ Y) :
    ∃ i : X ≃ Y, (∀ z ∈ tubeDomain w, i (e (jump w v z)) = j (e (twist w z))) ∧
      ∀ x ∉ e '' closedTubeDomain (w / 2), i x = j x := by
  obtain ⟨i, hi, hi'⟩ := match_extension he (jump_bij w v) (twist_bij w)
  refine ⟨i.trans j, fun z hz => congrArg j (hi z hz), fun x hx => congrArg j ?_⟩
  by_cases hx' : x ∈ e '' tubeDomain w
  · obtain ⟨y, hy, rfl⟩ := hx'
    obtain ⟨z, hz, rfl⟩ := (jump_bij w v).surjOn hy
    have hz' : z ∉ closedTubeDomain (w / 2) := fun hz' => hx ⟨jump w v z, hz', rfl⟩
    rw [hi z hz, twist_jump hw hv hz']
  · exact hi' x hx'

end Yamabe.Surgery.ArcTorus.MeridianTwist

end

end

end OAI
