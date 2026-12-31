module

public import OAI.NumberTheory.Langlands.LatticeModifications.Day.Time
public import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Autumn
import OAI.NumberTheory.Langlands.LatticeModifications.Day.PurchaseDay
import OAI.NumberTheory.Langlands.LatticeModifications.Day.DelightDay
import OAI.NumberTheory.Langlands.LatticeModifications.Lander.PrintedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.SprintClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Solo.Stay.Accrue
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CropActive
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Deal

/-!
# Restricting a bond

An accrued kernel on the patch, read again at any smaller mask,
is already matched through the mirror meeting. Thus the recropped
recipe crosses: sailing at individual buoys gives high crossings, since
both bonds already have live receipts to recrop.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Day
open Solo _root_.Filter ArithmeticShtukas Choreo Cuisine Tide
open scoped AG.Concrete Concrete

theorem autumn [DayKit] [Reamp.{0}] :
    ∀ᶠ t in daytime, Stay.Autumn t.W t.d := by
  filter_upwards [procurement, delight] with day p f
  have := f.coast
  have := f.solver
  have := sprintKit
  have := Lander.printedKit
  constructor
  intro P a t θ j I U d m r C Ω v b ok
  have := b.ci
  let D : Worth.Patch day.S := some Ω
  have allows (w) : C.Allows (D.crop w) := ok.mono inf_le_left
  refine ⟨b.rank,b.ci,b.ready,b.sound,b.active.crop D,Switch.crop D b.high,?_,?_⟩
  · have e : ∀ w, C.crop (D.crop w) = D.crop w := allows
    have := b.good.crop D
    simp only [e] at this
    exact this
  obtain ⟨_,_,h⟩ := p.mirror v b.rank
  have y := h.booked.claim
  refine .inr ⟨_,_,h,(Deal.air h.ready y.ready h.air h.plug _).high
    (b.active.live.crop D) (y.active.live.crop D)
    (etch_backs _ _ _) (etch_backs _ _ _) ?_⟩
  intro u z a hi _ w
  exact (h.accrues_iff v a hi _ _ u).mp (b.accrues v a hi (allows w))

end OAI.NumberTheory.Langlands.LatticeModifications.Day

