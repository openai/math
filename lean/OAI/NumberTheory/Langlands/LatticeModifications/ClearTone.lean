module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tuned
import OAI.NumberTheory.Langlands.LatticeModifications.RayBeam.BeamDir
import OAI.NumberTheory.Langlands.RadialEnd
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# The humming beam comes from a generic state

At any one rate, in a generic cone there is a single clear state inducing
the hum in all valid choirs preserving the clear subsystem. This is
essentially thermal transfer. We need the assertion at **all** times:
all generic thermal points are clear, travel to their local counterparts,
and (using any such choir) form a ray. Thus we can use the unit-time generic
state and dilate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open EN Compression Lab

namespace Micro

variable (m : Micro) (ι : Type) [Fintype ι]

def toneAt (H : Geo finiteKit) (t : ℝ) : State H (m.spareLab ι) :=
  tensPi (Parts.fpi _) fun s => (m.box ι s).thermal H t

def clearTone (H : Geo finiteKit) : State H (m.spareLab ι) :=
  m.toneAt ι H 1

variable [ThermalNaturalAPI] {H : Geo finiteKit} [IsCone H] (C : Clear H)

private theorem tone_mem {w : ℝ} (hH : Basic H w) {t : ℝ} (ht : 0 ≤ t) :
    m.toneAt ι H t ∈ C.set _ := by
  have k := ThermalNaturalAPI.transfer C (Solar.id H) hH hH (fun _ _ _ _ _ => rfl)
  classical
  refine tensPi_induct (Parts.fpi _)
    (fun _ A g => g H (fun s => (m.box ι s).thermal H t) ∈ C.set A)
    ?_ ?_ ?_
  · simpa using C.line finiteKit.unit 0
  · exact fun i _ _ _ _ ih => C.prod _ _ (k.thermal _ ht).1 ih
  exact fun _ e _ ih => C.gate e _ ih

theorem clearTone_mem {w : ℝ} (hH : Basic H w) :
    m.clearTone ι H ∈ C.set _ :=
  tone_mem m ι C hH zero_le_one

variable {K : LabelKit} {G : Geo K} {R : RateAtlas K} {w : PosReal}
    {p : Nat.Primes} {Q : Choir R G p} [ThermalAPI]

theorem image_dilate_clearTone
    (hH : Basic H w) (hQ : Q.Valid) (f : Solar H (G.pull (R w)))
    (hf : C.Preserved f)
    {t : ℝ} (ht : 0 ≤ t) :
    repeated (f (dilate t (m.clearTone ι H))) =
      ((m.hum (G := G) (R := R) ι).take w).point t := by
  let z := (m.hum (G := G) (R := R) ι).take w
  have k := ThermalNaturalAPI.transfer C f hH (hQ.good w).toBasic hf
  have image {s : ℝ} (hs : 0 ≤ s) :
      f (m.toneAt ι H s) = (m.hum (G := G) (R := R) ι).point s w := by
    rw [hQ.hum _ _ hs]
    classical
    refine tensPi_induct (Parts.fpi _)
      (fun _ _ g => f (g H (fun j => (m.box ι j).thermal H s)) =
        g _ (fun j => (m.box ι j).thermal _ s)) ?_ ?_ ?_
    · exact f.map_zero _
    · intro i _ _ _ _ ih
      rw [f.map_tens, ih, (k.thermal _ hs).2]
    · intro _ e _ ih
      rw [f.map_push, ih]
  let x : RayBeam (State H (m.spareLab ι)) := {
    point := m.toneAt ι H
    variance := z.variance
    start := by
      apply dist_eq_zero.mp
      rw [← f.norm, image le_rfl, RayBeam.start]
      exact dist_self _
    ray := by
      intro a b ha hb
      rw [← hf _ _ (tone_mem m ι C hH ha) _ (tone_mem m ι C hH hb), image ha, image hb]
      exact z.ray ha hb }
  have e : dilate t (m.clearTone ι H) = m.toneAt ι H t := by
    change dilate t (x.point 1) = x.point t
    rw [← x.dir_ray ht, ← x.dir_ray zero_le_one, ← radialEnd_ray_zero, radialEnd_back]
  rw [e, image ht]
  rfl

end Micro

/-- The analogous assertion for the pilot's anchor beam (and any other anchor). -/
theorem image_dilate_anchors {K : LabelKit} {G : Geo K} {R : RateAtlas K} {w : PosReal}
    {H : Geo finiteKit} [IsCone H]
    (f : Solar H (G.pull (R w))) (A : Lab finiteKit) {t : ℝ} (ht : 0 ≤ t) :
    repeated (f (dilate t (anchor H A 1))) =
      ((RayBeam.anchors R G A).take w).point t := by
  rw [dilate_anchor _ _ _ ht, mul_one, f.map_anchor]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications
