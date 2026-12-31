module

public import OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid.Kick
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedGrowth

/-!
# Room for real displacements
-/

open Filter Real

namespace OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
variable {I : Type*} {U : UFrame I} {m : I → Micro}

private theorem dyad (U : UFrame I) (a : I → ℝ) :
    ∀ᶠ i in U.f, 0 < Speed.dyad (a i) ∧ a i - log 2 < log (Speed.dyad (a i)) ∧
      log (Speed.dyad (a i)) ≤ a i :=
  .of_forall fun _ => ⟨Speed.dyad_pos _,Speed.lt_log_dyad _,Speed.log_dyad_le _⟩

private theorem ap {p q : I → Prop} (f : ∀ᶠ i in U.f, p i → q i)
    (h : ∀ᶠ i in U.f, p i) : ∀ᶠ i in U.f, q i :=
  h.mp f

variable (hm : BigMicro U m)
include hm

private theorem eta (t : Tuner) :
    ∀ᶠ i in U.f, 0 < (t.scale (m i)).η ∧
      (t.scale (m i)).η ≤ exp (-((m i).lg^10)) := by
  have b := Eventually.of_forall (f := U.f) fun i => And.intro
    (show (0:ℝ) < (m i).smoothQ.val by positivity) (m i).lg_le_log_smoothQ
  change ∀ᶠ i in U.f, (0:ℝ) < 1 / (t.d.val * ((m i).smoothQ.val : ℝ)) ∧
    1 / (t.d.val * ((m i).smoothQ.val : ℝ)) ≤ exp (-((m i).lg^10))
  refine Eventually.and (.of_forall fun _ => by positivity) ?_
  growth [hm.scale,b,(show (0:ℝ) < t.d.val by positivity)]

public theorem kick (t : Tuner) (q : Gears) (x : Chip) :
    ∀ᶠ i in U.f, KickSettings t q x (m i) := by
  have ord := dyad U (fun i => -((m i).lg^6))
  have sm := dyad U (fun i => -((m i).lg^8))
  refine ap (ap (ap (ap (ap (ap (.of_forall fun i => @KickSettings.mk t q x (m i)) ?_) ?_) ?_) ?_) ?_) ?_
  · growth unfold [Micro.smoothBlur, Micro.ordinaryBlur] [hm.scale,ord,sm]
  · growth unfold [ampBound, cutoff, scale, Micro.gain, Micro.pulse, Micro.smoothBlur,
      Micro.ordinaryBlur, tiny] [hm.scale,ord,sm,hm.scan q x]
  · growth unfold [ampBound, cutoff, scale, Micro.pulse, band, Micro.bandwidth,
      Micro.ordinaryBlur, tiny] [hm.scale,ord,hm.gain,hm.scan q x]
  · growth unfold [ampBound, cutoff, scale, Micro.gain, Micro.pulse, Micro.smoothBlur,
      band, Micro.bandwidth, tiny] [hm.scale,sm,hm.scan q x,eta hm t]
  · growth unfold [slope, cutoff, tiny] [hm.scale,hm.scan q x,eta hm t]
  · growth unfold [slope, cutoff, tiny] [hm.scale,hm.scan q x]

public theorem quiet (q : Gears) (x : Chip) :
    ∀ᶠ i in U.f, QuietSettings q x (m i) := by
  refine ap (ap (ap (ap (ap (ap (.of_forall fun i => @QuietSettings.mk q x (m i)) ?_) ?_) ?_) ?_) ?_) ?_
  · growth unfold [tight, loose, scale] [hm.scale,hm.scan q x,hm.gain]
  · growth unfold [loose, tiny] [hm.scale]
  · growth unfold [tight, scale, band, Micro.bandwidth, detectorError, Micro.detBlur]
      [hm.scale, hm.scan q x, hm.gain,
        dyad U (fun i => (m i).lg ^ 3 - 0.75 * (m i).lg - log (m i).gain)]
  · growth unfold [loose, band, Micro.bandwidth, tiny, Micro.oscBlur]
      [hm.scale,dyad U (fun i => -((m i).lg^(5.5:ℝ)))]
  · growth unfold [loose, band, Micro.bandwidth, tiny, Micro.ordinaryBlur]
      [hm.scale,dyad U (fun i => -((m i).lg^6))]
  · growth unfold [loose, band, Micro.bandwidth, tiny, Micro.finerBlur]
      [hm.scale,dyad U (fun i => -((m i).lg^(6.2:ℝ)))]

public theorem bound_base (t : Tuner) (ι : Type) [Fintype ι] :
    ∀ᶠ i in U.f, ∀ j, ‖t.base (m i) ι j‖ ≤ band (m i) := by
  have bits : ∀ᶠ i in U.f, (m i).lg ^ 200 ≤ (m i).bits := .of_forall fun _ => Nat.le_ceil _
  have fit : ∀ᶠ i in U.f, t.Fits (m i) ι := by
    growth unfold [Tuner.Fits] [hm.scale,bits]
  have small : ∀ᶠ i in U.f, (t.width ι).C * ((m i).lg ^ 102)^2 ≤ (m i).lg ^ 300 := by
    growth [hm.scale]
  filter_upwards [fit,small] with i h k j
  rw [Tuner.base, norm_smul, Real.norm_eq_abs, abs_of_pos (m i).bandwidth_pos, band]
  gcongr
  exact ((t.sample_spec _ _ h).2 _).trans k

end OAI.NumberTheory.Langlands.LatticeModifications.ArchGrid
