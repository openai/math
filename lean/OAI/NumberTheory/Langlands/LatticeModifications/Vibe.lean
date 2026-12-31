module

public import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam
public import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRegister

import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Leaf waves

Assemble raw row rays (independent of the chip) to physical leaf experiments.
Chip dependence enters only rates, anchor speed and amplitudes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab EN Real

variable {K : LabelKit} {Leg : Type} {c : ClockData Leg}

/-- All rows of one leaf, straightened. -/
@[ext]
structure Vibe (R : RateAtlas K) (G : Geo K)
    (h : Chassis c) (m : Micro) (l : m.Leaf) where
  /-- Indexed by *row time*. -/
  row (r : h.Row m l) : RayBeam (R.Family G (m.equip (h.Axis m l r)))

namespace Vibe

variable {R : RateAtlas K} {G : Geo K} {h : Chassis c} {m : Micro}
variable {l : m.Leaf} (v : Vibe R G h m l)

instance : Zero (Vibe R G h m l) := ⟨⟨fun _ => 0⟩⟩

variable [Fintype Leg] (x : Chip)

def rowBeam (r : h.Row m l) : RayBeam (State G (h.rowLab R x m l r)) :=
  ((v.row r).take (h.rate x m l r)).scale (x.leafAmp m l)

def rowPart : RayBeam (State G (Lab.pack (h.rowLab R x m l))) :=
  RayBeam.pi (Parts.pack _) (v.rowBeam x)

lemma rowBeam_variance (r : h.Row m l) :
    (v.rowBeam x r).variance =
    x.leafAmp m l ^ 2 * (h.rate x m l r * (v.row r).variance) := rfl

lemma rowBeam_point (r : h.Row m l) (t : ℝ) :
    (v.rowBeam x r).point t =
      repeated ((v.row r).point (x.leafAmp m l * t) (h.rate x m l r)) := by
  unfold rowBeam
  simp only [RayBeam.scale,RayBeam.take]
  rw [abs_of_pos (show 0 < x.leafAmp m l by positivity)]

lemma rowPart_variance :
    (v.rowPart x).variance = ∑ r, (v.rowBeam x r).variance := rfl

/-- Choose anchor to standardize total variance, when possible. -/
def pilot : ℝ :=
  √(((m.nu/m.M)^2 - (v.rowPart x).variance) /
    (m.anchorRate * EN.rate (G.pull (R 1)) (Lab.ofFinite Bool)))

lemma pilot_nonneg : 0 ≤ v.pilot x := sqrt_nonneg _

def pilotBeam : RayBeam (State G (m.anchorLab R)) :=
  ((RayBeam.anchors R G (Lab.ofFinite Bool)).take m.anchorRate).scale (v.pilot x)

def leaf : RayBeam (State G (h.leafLab R x m l)) :=
  (v.pilotBeam x).tens (v.rowPart x)

lemma pilotBeam_point (t : ℝ) :
    (v.pilotBeam x).point t = anchor G (m.anchorLab R) (v.pilot x*t) := by
  simp only [pilotBeam, RayBeam.scale, abs_of_nonneg (pilot_nonneg ..)]
  rfl

lemma leaf_point (t : ℝ) :
    (v.leaf x).point t = anchor G (m.anchorLab R) (v.pilot x*t) ⊗ₑ
      tensPi (Parts.pack _) (fun r => (v.rowBeam x r).point t) := by
  rw [← pilotBeam_point]
  rfl

/-- Reparameterized beam: terminal score variance always peak² under Taut. -/
def voltage : RayBeam (State G (h.leafLab R x m l)) :=
  (v.leaf x).scale (m.M^2)

def Taut : Prop := (v.leaf x).variance = (m.nu/m.M)^2

lemma pilotBeam_variance :
    (v.pilotBeam x).variance = v.pilot x ^ 2 *
      (m.anchorRate * EN.rate (G.pull (R 1)) (Lab.ofFinite Bool)) := rfl

lemma leaf_variance :
    (v.leaf x).variance = (v.pilotBeam x).variance + (v.rowPart x).variance := rfl

lemma taut (ha : 0 < EN.rate (G.pull (R 1)) (Lab.ofFinite Bool))
    (hb : (v.rowPart x).variance ≤ (m.nu/m.M)^2) : v.Taut x := by
  unfold Taut
  rw [leaf_variance, pilotBeam_variance, pilot, sq_sqrt,div_mul_cancel₀,
    sub_add_cancel]
  · exact (mul_pos m.anchorRate.2 ha).ne'
  · exact div_nonneg (sub_nonneg.mpr hb) (mul_pos m.anchorRate.2 ha).le

lemma voltage_point (t : ℝ) :
    (v.voltage x).point t = (v.leaf x).point (m.M^2*t) := by
  simp only [voltage, RayBeam.scale, abs_of_nonneg (sq_nonneg m.M)]

variable {v x}

lemma Taut.voltage (hv : v.Taut x) : (v.voltage x).variance = m.peak ^ 2 := by
  change (m.M ^ 2) ^ 2 * (v.leaf x).variance = (m.M * m.nu) ^ 2
  rw [hv]
  field_simp

lemma pilot_eq {u : Vibe R G h m l}
    (e : ∀ r, (v.row r).variance = (u.row r).variance) :
    v.pilot x = u.pilot x := by
  simp only [pilot,rowPart_variance,rowBeam_variance,e]

lemma voltage_dist_sq {u : Vibe R G h m l}
    (e : ∀ r, (v.row r).variance = (u.row r).variance) (t : ℝ) :
    dist ((v.voltage x).point t) ((u.voltage x).point t) ^ 2 =
      ∑ r, h.rate x m l r *
        dist ((v.row r).point (x.leafAmp m l*(m.M^2*t)))
             ((u.row r).point (x.leafAmp m l*(m.M^2*t))) ^ 2 := by
  rw [voltage_point,voltage_point,leaf_point,leaf_point]
  unfold Chassis.leafLab
  rw [dist_tens_sq,pilot_eq e,dist_self,
    zero_pow (by decide : 2 ≠ 0), zero_add, dist_tensPi]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [rowBeam_point,rowBeam_point]
  exact RateAtlas.Family.dist_sq_apply ..

end Vibe

end OAI.NumberTheory.Langlands.LatticeModifications
