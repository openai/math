module

public import OAI.NumberTheory.ShaAV.SF.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Flags.Reading
import OAI.NumberTheory.ShaFiniteness.Flags.ScaledRead
import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
import OAI.NumberTheory.HeckeWeil.AR.ClipMetric

/- Modified from ShaFiniteness.Assembly.MeterAux; see also credits in ShaFiniteness. -/

/-!
# Auxiliary estimates on reading flags at a normalized site
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : ParamV} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)

theorem ch_signalV {M} (l : LayoutV u M) : s.meter.Ch l.y.bits (signalV s l) :=
  (s.meter.ch_read l.y.balanced l.y.dep).dil _

theorem len_signalV {M} (l : LayoutV u M) : len (signalV s l) = 0 := by
  simp [signalV, len_dil normer_posV.le]

@[money_unfold] def tailV (u : ParamV) := 1 / (u.Y : ℝ) ^ 15

omit [FlagTheory] in
lemma tail_boundV : tailV u ≤ tail := by unfold tail; money

/-- Relative clipping at the shrunken signal scale incurs a tiny Gaussian tail. -/
theorem dist_trim_leV (a : s.X) {r : TapeBits → u.Γ} (hr : Balanced r) :
    let x := dil (normerV u) (s.meter.read r)
    dist (cadd a x) (trim a (cadd a x)) ≤ tailV u := by
  intro x
  have hcut : -cutoff ≤ cutoff := by linarith [cutoff_pos]
  let y := clip x (-cutoff) cutoff
  have test : cadd a y ∈ Icc (shift a (-cutoff)) (shift a cutoff) := by
    have hc := inCap_clip x hcut
    rw [← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono le_rfl hc.1, cadd_mono le_rfl hc.2⟩
  apply ((projects_Icc (cadd a x) (monotone_shift a hcut)).dist_le test).trans
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add]
  apply (sq_le_sq₀ dist_nonneg (by money)).mp
  have h := s.meter.law_dil_read hr (normer_posV (u := u)).le
  rw [s.normalized, ENNReal.ofReal_one, one_smul, ← ParamV.g] at h
  refine (gaussian_clip h cutoff_pos).trans ?_
  rw [Real.coe_toNNReal _ (by money)]
  unfold cutoff
  money

end Assembly
end OAI.NumberTheory.ShaFiniteness
