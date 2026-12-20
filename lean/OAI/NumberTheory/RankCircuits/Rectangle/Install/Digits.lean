/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.DigitPage
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Wide
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.WakeDigit

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

lemma digits : DigitPage z.press where
  cut_vy p x y l := z.snip_iy p x y (z.mild l)
  cut_comp p x y w l _ := z.snip_comp p x.strip y.strip w.strip (z.mild l)
  arc_on p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).on
  arc_step p x a := (z.lunar_rainbow (z.step_digits p x.strip) a).slice
  arc_shift {p x a} _ _ _ := z.lunar_shift p x a
  arc_free_mass p x := z.lunar_free p x.strip
  cut_arc {_ _ _ a} p x y l _ := z.snip_lunar p x.strip y.strip (z.mild l) a
  arc_vy {_ _ _ a} p g _ := z.lunar_iy p g a
  arc_shift_vy {_ _ _ _ a} p x y g _ := z.lunar_shift_iy p x y (z.mildEq g) a
  cut_shift_zero p x y g b l := z.snip_shift_zero p x y (z.mild g) b (z.mild l)
  ey_arc_surj s p x l := z.launch_arc p s x (.of_le l.le)
  ey_prefix_eq s p x b _ g h l :=
    z.level_eq s x.strip ⟨p,b.strip,z.mildEq g.symm⟩ h (z.mild l)
  prefix_le_ey s p x b _ h l :=
    z.level_slot s x.strip p b.strip h (z.mild l)

end Boat
end OAI.NumberTheory.RankCircuits.Square
