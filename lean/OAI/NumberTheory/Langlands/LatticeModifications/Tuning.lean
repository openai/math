module

public import OAI.NumberTheory.Langlands.LatticeModifications.Playlist

/-!
# Pilot tuning checks for literal waveform recipes

Conditional reader supplements: numerical headroom at the pilot, spare
accompaniment and straightening levels used in Pressure/recession
measurement. Use on clear songs, at stages with good calibration
`Vox.OnAir`; uniform in actual seats of an arithmetic festival via
`Fleet.Feedback`. Not pressure/closure targets.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open Filter EN Compression ArithmeticIntersections Arith Real

variable {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
    {Leg : Type} [Fintype Leg] {c : ClockData Leg}
    {h : Chassis c} {m : Micro} {l : m.Leaf}

namespace Choir

variable {G : Geo K}

/-- Row beams track actual plays; pilot and speed hit numerical targets.
The argument H supplies the reference model (for thermal calibrations). -/
structure Pitched (Q : Choir R G p) (u : Tuner)
    (H : Geo finiteKit) (x : Chip) (S : h.Songs p m l) : Prop where
  tuned (r) : Q.InTune m (h.msg u m l r) (S r)
  levels : ((Q.vibe u S).rowPart x).variance = h.levels u H x m l
  headroom : h.levels u H x m l ∈ Set.Icc 0 (m.lg⁻¹ * (m.nu / m.M)^2)
  pilot : (Q.vibe u S).pilot x = h.knob u H x m l
  taut : (Q.vibe u S).Taut x

variable {Q : Choir R G p} {u : Tuner} {H H' : Geo finiteKit} {x : Chip}
    {S : h.Songs p m l}

lemma Pitched.knob_pos (hp : Q.Pitched u H x S) : 0 < h.knob u H x m l := by
  apply sqrt_pos_of_pos
  refine div_pos (sub_pos.mpr (lt_of_le_of_lt hp.headroom.2 ?_))
    (mul_pos m.anchorRate.2 (log_pos (by norm_num)))
  exact mul_lt_of_lt_one_left (by positivity) (inv_lt_one_of_one_lt₀ m.lg_gt)

/-- Changing reference model doesn't affect player if thermal
calibrations are the same. -/
lemma player_same (same : SameConstants H H' 1 1) :
    Q.player u H x S = Q.player u H' x S := by
  have hum (ι : Type) [Fintype ι] : m.humLevel H ι = m.humLevel H' ι := by
    refine Finset.sum_congr rfl fun s _ => ?_
    simpa only [div_one] using same.thermal_eq (m.box ι s) zero_le_one
  have eq : h.levels u H x m l = h.levels u H' x m l := by
    simp_rw [Chassis.levels, Chassis.level, hum, same.disp]
  funext t
  rw [player, player, Chassis.knob, Chassis.knob, eq]

end Choir

private lemma small {G : Geo K} {v : Vibe R G h m l} {x : Chip}
    (hc : Mesh.Caliber x v v) :
    (v.rowPart x).variance ≤ m.lg⁻¹ * (m.nu / m.M)^2 := by
  have hs : ∑ r, (m.M^2)^2 * (v.rowBeam x r).variance ≤ m.lg⁻¹ * m.peak^2 :=
    hc.small
  rw [← Finset.mul_sum, ← v.rowPart_variance] at hs
  apply le_of_mul_le_mul_right _ (show 0 < (m.M^2)^2 by positivity)
  rw [mul_comm]
  apply le_trans hs
  rw [Micro.peak]
  exact le_of_eq (by field_simp)

variable [GenericKit.{0}] [ThermalAPI] [ThermalNaturalAPI]

lemma Vox.OnAir.pitched
    {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
    {D : Vox R p C} {H : Geo finiteKit} {x : Chip} {S : h.Songs p m l}
    (air : D.OnAir h x m)
    (same : SameConstants H (D.geo.pull (R 1)) 1 1)
    (hq : D.choir.Valid) (hs : S.Clear) :
    D.choir.Pitched D.tuner H x S where
  tuned r := air.inTune _ _ _ (hs r).1 (hs r).2
  levels := air.levels same hq hs
  headroom := by
    rw [← air.levels same hq hs]
    exact ⟨RayBeam.variance_nonneg _, small (air.caliber hs hs)⟩
  pilot := air.knob same hq hs
  taut := air.taut hs

lemma Festival.pitched
    {B : Base} {T : PlaceTower}
    [HaveSys] [LengthComplete B.R.G] [SlopeTensor B.R] [NeutralTensor B.R]
    [VelocityKit.{0}] [(B.prime p).Central]
    {f : Festival B T R}
    (cal : f.Calibrated p) (hf : (f.fleet p).Feedback)
    (a : Chassis c) (x : Chip) :
    ∀ᶠ m in comap Micro.M atTop,
      ∀ {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
        [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
        (s : SkySample (B.prime p) C), s.Actual →
      ∀ l (S : a.Songs p m l), S.Clear →
      (f.choir s.e).Pitched f.tuner (f.sky.gen.pull (R 1)) x S := by
  filter_upwards [hf a x] with m fb
  intro C _ _ _ _ _ _ _ _ s hs l S cl
  exact (fb (f.has_soloist s hs)).pitched (cal.thermal 1 s.e) (cal.choir s.e) cl

end OAI.NumberTheory.Langlands.LatticeModifications
