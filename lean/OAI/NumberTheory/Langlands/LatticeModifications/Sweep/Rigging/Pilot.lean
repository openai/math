module

import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Taut
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Dash

/-!
# Caller formation: pick a pilot and fit a cable
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

variable [Probe.PricingAPI]

/-- Readiness of a schedule with respect to the bulletin. -/
def Rigging.Pilots (r : Rigging) (u : Schedule) : Prop :=
  u.OK ∧ u.m = r.meter ∧ ∀ n η, 0 < η → ∃ ε > 0,
    ∀ {X Y : Inn} (c : Cable u.G.d X.dial Y.dial) σ ξ,
      c.Taut σ r X.home ξ →
      c.a ≤ ε → c.offset ≤ ε → ξ ≤ ε →
      c.t = u.G.label n → n < u.size →
      c.Prompt u n ∧ c.Locked u n η

def Rigging.Ready (r : Rigging) (G : Grid) (size : ℕ) : Prop :=
  ∃ w k, r.Pilots ⟨G,r.meter,w,k,size⟩


theorem Rigging.OK.ready {r : Rigging} (ok : r.OK) (G : Grid) (size : ℕ) :
    r.Ready G size := by
  obtain ⟨w,hw⟩ := Meter.watch ok.1
  choose k one ask using fun n => ok.2 (G.label (n+1))
    (w.spot G.d (G.label (n+1))) |(G.label n : ℝ)|
  refine ⟨w,k,⟨ok.1,hw,one⟩,rfl,?_⟩
  intro n η hη
  obtain ⟨ε,p,t⟩ := ask n η hη
  obtain ⟨v,a,h⟩ := Meter.small_box ok.1 (margin_pos n)
    ((margin_le n).trans (by norm_num)) I.im_pos
  refine ⟨min ε (min w.r v), ?_, ?_⟩
  · have := w.pos
    positivity
  intro X Y c σ ξ live ha he hx l range
  rw [le_min_iff, le_min_iff] at ha he
  refine ⟨⟨range, ⟨ha.2.1,?_⟩, h ha.2.2 (by rw [abs_zero]; exact a.le) le_rfl, l⟩, ?_⟩
  · exact (sub_le_iff_le_add'.mp he.2.1)
  · have po : 0 ≤ c.offset := sub_nonneg.mpr (by exact_mod_cast live.ty)
    exact live.promise _ _ _ _ _ _ t ha.1
      (by rw [abs_of_nonneg po]; exact he.1) (hx.trans (min_le_left ..))

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
