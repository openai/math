module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Power
import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.KickGrowth
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Asymptotic settings
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid

open Real Compression Filter

private theorem combine {a b c d : ℝ} (h : a ≤ b) (k : c ≤ d)
    (ha : 0 ≤ a) (hd : 0 ≤ d) : a*c ≤ b*d :=
  (mul_le_mul_of_nonneg_left k ha).trans (mul_le_mul_of_nonneg_right h hd)

variable {I : Type*} {U : UFrame I} {m : I → Micro}
  (hm : BigMicro U m)

include hm

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  (h : Chassis c) (x : Chip)

public theorem detector_loud :
    ∀ᶠ i in U.f, (m i).M ^ (0.004 : ℝ) ≤ loud h x (m i) none (.inr none) ∧
      loud h x (m i) none (.inr none) ≤ (m i).M ^ (0.006 : ℝ) := by
  change ∀ᶠ i in U.f, (m i).M ^ (0.004 : ℝ) ≤
    (m i).M * x.amp (m i) * √((m i).wt (x.detW (m i))) ∧
    (m i).M * x.amp (m i) * √((m i).wt (x.detW (m i))) ≤ (m i).M ^ (0.006 : ℝ)
  have det := Eventually.of_forall (f := U.f) fun i =>
    And.intro ((m i).le_wt (x.detW_pos (m i))) ((m i).wt_le (x.detW_pos (m i)))
  apply Eventually.and <;> growth unfold [Chip.detW] [hm.scale,hm.amp x,det]

public theorem settings [ShellAPI] [ThermalAPI] (q : Gears) (t : Tuner)
    (ripe : ∀ᶠ i in U.f, ∀ l r, Ripe (m i) (h.msg t (m i) l r))
    (hw : ∀ᶠ i in U.f, ∀ l, x.leafAmp (m i) l ≤ 1 ∧
      ∑ r, h.wt x (m i) l r ≤ (m i).lg^6) :
    ∀ᶠ i in U.f, Settings h t q x (m i) := by
  have load : ∀ᶠ i in U.f, ∀ l r, loud h x (m i) l r ≤ (m i).M ^ (1.001 : ℝ) := by
    have k : ∀ᶠ i in U.f, (m i).M * 1 * √((m i).lg^6) ≤ (m i).M ^ (1.001 : ℝ) := by
      growth [hm.scale]
    filter_upwards [hw,k] with i g b l r
    refine le_trans ?_ b
    unfold loud
    gcongr
    · exact (g l).1
    · exact (Finset.single_le_sum (f := h.wt x (m i) l)
        (fun _ _ => by positivity) (Finset.mem_univ r)).trans (g l).2
  have base := eventually_all.mpr (fun b => bound_base hm t (h.Ax b))
  have tiny_error : ∀ᶠ i in U.f, ∀ b, playErr (h.Ax b) (m i) (tiny (m i)) ≤
      (m i).M ^ (-8 : ℝ) := by
    refine eventually_all.mpr fun b => ?_
    growth unfold [playErr,tiny,Micro.soot] [hm.scale]
  have det_error : ∀ᶠ i in U.f,
      playErr (h.Ax none) (m i) (detectorError (m i)) ≤ (m i).M ^ (-0.06 : ℝ) := by
    growth unfold [playErr,tiny,detectorError,Micro.soot] [hm.scale]
  have room : ∀ᶠ i in U.f,
      3 * (m i).soot < 1 ∧ tiny (m i) ≤ 1/2 ∧ cycle (m i) ≤ 1 ∧
      (m i).M ^ (1.001 : ℝ) * ((m i).M ^ (-8 : ℝ) +
        2 * thermalC * (t.d.val * cycle (m i))^2) +
        tiny (m i) ≤ (m i).M ^ (-0.35 : ℝ) ∧
      (m i).M ^ (1.001 : ℝ) * (m i).M ^ (-8 : ℝ) ≤ (m i).M ^ (-0.001 : ℝ) ∧
      (m i).M ^ (0.006 : ℝ) * (m i).M ^ (-0.06 : ℝ) ≤ (m i).M ^ (-0.001 : ℝ) := by
    repeat' apply Eventually.and
    all_goals growth unfold [Micro.soot,tiny,cycle] [hm.scale]
  have T : Tendsto m U.f (comap Micro.M atTop) := tendsto_comap_iff.mpr hm
  filter_upwards [load,base,tiny_error,det_error,room,kick hm t q x,quiet hm q x,
    ripe,T.eventually ShellAPI.fire,detector_loud hm h x]
    with i g b e f r k a j fire det
  obtain ⟨r1,r2,r3,r4,r5,r6⟩ := r
  refine ⟨k,a,⟨fire,r1⟩,r2,r3,b,j,fun _ => le_trans ?_ r4,
    fun _ _ => le_trans ?_ r5,le_trans ?_ r6⟩
  · have : 0 < thermalC := zero_lt_one.trans_le one_le_thermalC
    exact add_le_add (combine (g ..) (add_le_add (e none) le_rfl)
      (by positivity) (by positivity)) le_rfl
  · exact combine (g ..) (e _) (by positivity) (by positivity)
  · exact combine det.2 f (by positivity) (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
