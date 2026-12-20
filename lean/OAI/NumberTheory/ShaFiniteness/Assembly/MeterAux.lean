module

public import OAI.NumberTheory.ShaFiniteness.Assembly.Trial
public import OAI.NumberTheory.ShaFiniteness.Flags.Reading
public import OAI.NumberTheory.ShaFiniteness.Flags.GaussianClip
public import OAI.NumberTheory.HeckeWeil.AR.ClipMetric

/-!
# Auxiliary estimates on reading flags at a normalized site
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.HeckeWeil.AR Ops Terminal
open Set hiding pair_comm

variable {u : Param} {n k : ℕ}
variable [FlagTheory.{1}] {V B : Type} [Fintype V] {w : V → ℝ}

variable (s : Site w B)

theorem ch_signal {M} (l : Layout u M) : s.meter.Ch l.y.bits (signal s l) :=
  (s.meter.ch_read l.y.balanced l.y.dep).dil _

theorem len_signal {M} (l : Layout u M) : len (signal s l) = 0 := by
  simp [signal, len_dil (by positivity : 0 ≤ (√u.g)⁻¹)]

theorem unit_read {r : TapeBits → u.Γ} (hr : Balanced r) :
    size (dil (√u.g)⁻¹ (s.meter.read r)) = 1 := by
  apply (sq_eq_sq₀ (size_nonneg _) zero_le_one).mp
  rw [size_dil (by positivity), mul_pow, s.meter.size_read_sq hr, s.normalized, one_mul,
    inv_pow, Real.sq_sqrt u.g_pos.le, ← Param.g, inv_mul_cancel₀ u.g_pos.ne', one_pow]

theorem size_signal {M} (l : Layout u M) : size (signal s l) = 1 :=
  unit_read s l.y.balanced


theorem law_unit_chamber {I x} (hx : s.meter.Ch I x) (h : size x = 1) :
    displ 0 x = ProbabilityTheory.gaussianReal 0 1 := by
  obtain ⟨z,-,rfl⟩ := hx
  have v := s.meter.size_eval_sq z
  rw [s.normalized, one_mul, h, one_pow] at v
  rw [s.meter.law_eval, s.normalized, ← v]
  simp

/-- Relative clipping of a sum at unit signal scale incurs only the Gaussian tail. -/
theorem dist_trim_le (a : s.X) {x I} (hx : s.meter.Ch I x) (h : size x = 1) :
    dist (cadd a x) (trim a (cadd a x)) ≤ tail := by
  have hcut : -cutoff ≤ cutoff := by linarith [cutoff_pos]
  let y := clip x (-cutoff) cutoff
  have test : cadd a y ∈ Icc (shift a (-cutoff)) (shift a cutoff) := by
    have hc := inCap_clip x hcut
    rw [← cadd_anchor, ← cadd_anchor]
    exact ⟨cadd_mono le_rfl hc.1, cadd_mono le_rfl hc.2⟩
  apply ((projects_Icc (cadd a x) (monotone_shift a hcut)).dist_le test).trans
  apply (dist_cadd_le ..).trans
  rw [dist_self, zero_add]
  apply (sq_le_sq₀ dist_nonneg tail_pos.le).mp
  exact (gaussian_clip (law_unit_chamber s hx h) cutoff_pos).trans (by norm_num [cutoff,tail])

end Assembly
end OAI.NumberTheory.ShaFiniteness
