module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Recovery
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.MapProof
import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.AirClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Physical
import OAI.NumberTheory.Langlands.LatticeModifications.Worth.CameraClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Hint.Roof
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Anchor scalar recovery deployment
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter

theorem Day.recovery [DayKit] :
    ∀ᶠ t in Day.daytime, (∀ i, 0 < t.S.clock.dim i) →
    ∀ p, t.S.Strong p → ∀ l : t.S.Scope p, Anchor.Recovery (t.W.fleet p) l t.d := by
  apply Day.eventually_iff.mpr
  refine Eventually.of_forall fun _ F _ _ S W _ hd => ?_
  obtain ⟨D,roof⟩ := Hint.roofs S hd
  filter_upwards [eventually_le_atBot D] with d le pos p hs l
  have rig := W.rigorous p
  have sweep : (W.fleet p).SweepLaw.{0} := W.sweep p
  intro a b k r h
  refine Anchor.Wind.recovery (Anchor.windLaw hs rig sweep l) rig ?_ h
  have r : Anchor.Roof (W.fleet p) l D := roof (Worth.camera rig sweep hd hs pos l)
  intro a b K R law I e valid thru
  have ap (A) : d.apertureX b.root K R e.r.x A ≤ D.apertureX b.root K R e.r.x A :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (Daylight.rate_le le _ _ _) law.pos.le)
      (Finset.sum_nonneg fun i _ => (e.r.x i).width_pos.le)
  exact r law e valid ⟨thru.left.trans (ap _), thru.right.trans (ap _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications
