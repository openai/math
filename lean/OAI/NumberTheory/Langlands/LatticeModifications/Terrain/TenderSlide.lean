module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tender
public import OAI.NumberTheory.Langlands.LatticeModifications.ColorSlide
import OAI.NumberTheory.Langlands.LatticeModifications.ClockBasic

/-!
Quantitative transfer of query under recutting.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace Terrain

open Supply Query

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop}
    (o : Outpost B) {l : S.Scope o.p} {y y' : ℕ → S.QuakeShape}

theorem tender_slide {f : Face} {r : ℕ → S.Leg → ℝ}
    {t : Terrain l y} {u : Terrain l y'}
    (hs : t.sched.Slides u.sched f r)
    {w : Sigils} (hw : w.forget.face ⊆ f)
    {n m : ℕ} (hn : n ≤ m)
    (h : rects o u w n ⊆ rects o t w m)
    (he : toll m ≤ toll n / ∏ i ∈ w.forget.slots, S.clock.vol (r i))
    {x} (p : tender o t w m x) : tender o u w n x := by
  constructor
  · apply p.1.trans
    have hp : 0 < ∏ i ∈ w.forget.slots, S.clock.vol (r i) :=
      Finset.prod_pos fun _ _ => S.clock.vol_pos _
    rw [hs.harvest hw, show u.unit B.gears w =
      t.unit B.gears w / ∏ i ∈ w.forget.slots, S.clock.vol (r i) from hs.unit hw ..,
      ← mul_div_assoc, ← div_mul_eq_mul_div, add_div, mul_div_cancel_right₀ _ hp.ne']
    exact mul_le_mul_of_nonneg_right (by gcongr) (unit_pos ..).le
  · intro a ha
    exact (p.2 a (h ha)).trans
      (mul_le_mul_of_nonneg_right (toll_anti hn) w.mass_pos.le)

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
