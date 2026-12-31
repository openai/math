module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feedback

/-!
# Common pilot knob

Since all calibrations depend only on the common thermal calibration
constants, so does the pilot knob controlling how much variance is
delegated to the extra stationary component of the wave.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open EN Compression Real

lemma Compression.SameConstants.disp
    {G H} {a b} (h : SameConstants G H a b)
    {ι : Type} [Fintype ι] {M} (z : Msg ι Unit M) :
    z.disp G a = z.disp H b := by
  simp only [Msg.disp, correction, h.c2_eq]

/-- Squared speed budgeted for the accompaniment. -/
def Micro.humLevel (m : Micro) (H : Geo finiteKit) (ι : Type) [Fintype ι] :=
  ∑ s, dist ((m.box ι s).thermal H 1) 0 ^ 2

variable {Leg : Type} [Fintype Leg] {c : ClockData Leg}

namespace Chassis
variable (h : Chassis c) (t : Tuner) (H : Geo finiteKit) (x : Chip) (m : Micro) (l : m.Leaf)

def level (r : h.Row m l) : ℝ :=
  (h.msg t m l r).disp H 1 + m.humLevel H (h.Axis m l r)

def levels : ℝ :=
  ∑ r, x.leafAmp m l ^ 2 * (h.rate x m l r * h.level t H m l r)

/-- Pilot knob in a given execution with reference calibration model H. -/
def knob : ℝ :=
  √(((m.nu / m.M)^2 - h.levels t H x m l) / (m.anchorRate * log 2))

lemma knob_nonneg : 0 ≤ h.knob t H x m l := sqrt_nonneg _

end Chassis

namespace Vox

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} {p : Nat.Primes}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [ThermalAPI] [ThermalNaturalAPI]
variable {h : Chassis c} {m : Micro} {l : m.Leaf} {D : Vox R p C}
  {H : Geo finiteKit} {S : h.Songs p m l} {x : Chip}

lemma humLevel (same : SameConstants H (D.geo.pull (R 1)) 1 1)
    (hq : D.choir.Valid) (ι : Type) [Fintype ι] :
    (m.hum (R := R) (G := D.geo) ι).variance = m.humLevel H ι := by
  rw [hq.hum_variance, Micro.humLevel]
  apply Finset.sum_congr rfl
  intro s _
  simpa using (same.thermal_eq (m.box ι s) zero_le_one).symm

variable (air : D.OnAir h x m)
  (same : SameConstants H (D.geo.pull (R 1)) 1 1)
  (hq : D.choir.Valid)
include air same hq

lemma OnAir.level (r) (hs : (S r).Sane) (hb : (S r).Bounded m.coarse) :
    ((D.vibe S).row r).variance = h.level D.tuner H m l r := by
  have sing := (air.inTune _ _ _ hs hb).variance_eq
  rw [← same.disp] at sing
  exact congrArg₂ (· + ·) sing (humLevel same hq _)

lemma OnAir.levels (hs : S.Clear) :
    ((D.vibe S).rowPart x).variance = h.levels D.tuner H x m l := by
  rw [Vibe.rowPart_variance, Chassis.levels]
  apply Finset.sum_congr rfl
  intro r _
  rw [Vibe.rowBeam_variance, air.level same hq _ (hs r).1 (hs r).2]

lemma OnAir.knob (hs : S.Clear) :
    (D.vibe S).pilot x = h.knob D.tuner H x m l := by
  rw [Vibe.pilot, Chassis.knob, air.levels same hq hs]
  have h : EN.rate (D.geo.pull (R 1)) (Lab.ofFinite Bool) = log 2 := by
    rw [(hq.good 1).rate]
    change 1 * log (Nat.card Bool) = log 2
    norm_num
  rw [h]

end Vox

end OAI.NumberTheory.Langlands.LatticeModifications
