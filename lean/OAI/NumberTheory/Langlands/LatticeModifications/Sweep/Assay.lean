module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pinion
public import OAI.NumberTheory.Langlands.Probe.VerticalAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Tempo
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Pinion.Scan
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Lumen
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.DG.DMap.DMapDisplay
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.RankBand
import OAI.NumberTheory.Langlands.PriceCuts
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Effective pinion quotes and tests
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Probe

namespace Pinion.Valid

variable {X Y : Dial} {P : Pinion X Y} {m : Meter} {a b η δ : ℝ}
    (ok : P.Valid m a b) {z : ℍ} (sm : m.Small z a b δ)
include ok

lemma stamp (z : ℍ) : (X.price z).Display (Y.price z) P.src.h :=
  DMap.shows_one.mp (ok.source z)

include sm

lemma charge (v) :
    ‖(Y.price z).Z (P.cone.obj v)‖ ≤ δ * (X.price z).mass v := by
  rw [eq_sub_iff_add_eq'.mpr ((Y.price z).add (ok.triangle v).choose_spec.ext).symm,
    (ok.stamp z).charge]
  simpa using (ok.target z δ sm v).charge

lemma fits (hc : δ ≤ 1/128) (he : δ ≤ η) : (P.gate z).Fits z η := by
  constructor
  · intro p v h
    exact (Y.price z).ge_right (ok.triangle v).choose_spec.ext
      ((ok.target z δ sm v).lower h |>.weaken (by linarith))
      ((ok.stamp z).ge_iff.mpr h) (by linarith)
  · intro p v h
    obtain ⟨_,s⟩ := Y.C.triCat.exists_susp (P.src.obj v)
    exact (Y.price z).low_ext ((ok.triangle v).choose_spec.ext.rot s)
      ((Y.price z).low_mono ((ok.target z δ sm v).upper h) (by linarith))
      ((Y.price z).low_mono (((Y.price z).low_susp s).mpr ((ok.stamp z).low h)) (by linarith))

  · intro v
    apply ((Y.price z).mass_triangle_right (ok.triangle v).choose_spec.ext).trans
    rw [(ok.stamp z).mass]
    nlinarith [(ok.target z δ sm v).mass, (X.price z).mass_nonneg v]
  · intro v
    exact (ok.charge sm v).trans (mul_le_mul_of_nonneg_right he ((X.price z).mass_nonneg _))

end Pinion.Valid

theorem pinionAPI [PricingAPI] [VerticalAPI] [Price.Brody] [FundingAPI] :
    PinionAPI := by
  constructor
  · exact fun _ _ _ => ⟨_,mast_one_le ..,fun h ok sc => sc.covers _ _ h ok⟩
  intro d z minTest m hm
  let c (u) := Real.exp (orbit d I u)
  let t (x : ℚ) := (gauge (one d)).range (here I) |(x:ℝ)|
  obtain ⟨tests,l,K,hK,useK⟩ := Lumen.measure d z minTest c t
  refine ⟨tests,l,?_⟩
  intro η hn
  let δ := min (min η (1/128)) (η/K)
  have hd : 0 < δ := by unfold δ; positivity
  have de : δ ≤ η := (min_le_left ..).trans (min_le_left ..)
  have le : δ ≤ 1/128 := (min_le_left ..).trans (min_le_right ..)
  have save : K * δ ≤ η := by
    rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right ..)
  obtain ⟨r,hr,bx⟩ := m.small_box hm hd (by linarith)
    (lt_min z.im_pos (show 0 < 1 by norm_num))
  refine ⟨min r δ, by positivity,?_⟩
  intro X Y P s a b h ok ha hb
  have sm := @bx a b (ha.trans (min_le_left ..)) (hb.trans (min_le_left ..))
  refine ⟨ok.fits (sm (min_le_left ..)) le de, ?_⟩
  intro v hit
  have mass := (X.price I).mass_nonneg v
  refine (useK h (mul_nonneg hd.le mass) ?_ ?_).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right save mass)
  · intro u hu
    refine (ok.charge (sm ((min_le_right ..).trans hu)) v).trans ?_
    rw [mul_left_comm (c u), ← (ok.stamp I).mass, ← (ok.stamp u).mass]
    exact mul_le_mul_of_nonneg_left ((h.spins I u).mass _) hd.le
  · intro x hx
    refine (hit x hx).trans ?_
    rw [mul_left_comm (t x), ← (ok.stamp I).mass, ← (h I).mass]
    exact mul_le_mul (min_le_right ..)
      ((Probe.funded (one d) ⟨_,s.base.full⟩ (here_mem I)).range (here_mem I)
        (x := pt x) (fun _ => le_rfl) _)
      (s.base.P.mass_nonneg _) hd.le

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
