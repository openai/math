/- Changed for OAI.NumberTheory.EllipticRank: install on a fair Boat. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Install.Casting
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Kernel
public import OAI.NumberTheory.RankCircuits.Rectangle.Lens.Rendezvous
public import OAI.NumberTheory.RankCircuits.Rectangle.Compass.Sword
public import OAI.NumberTheory.RankCircuits.Rectangle.LensPage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

namespace Boat

open HX Flow
set_option synthInstance.maxSize 4096

variable [PrismAPI] (z : Boat) [Fair z]

open Hinge

lemma lenses : LensPage z.press where
  lo_surj := full_Lo (z := z)
  hi_surj := full_Hi (z := z)
  dim_Lens_mass := glass_dim (z := z)
  lo_ey := sights_launch (z := z)
  ey_joint h x g := sights_fill (z := z) h x (.of_le g.le)
  le_lo_ker h := ker_Lo_above (z := z) h
  lo_ker_le h := ker_Lo_below (z := z) h
  le_hi_ker h g := ker_Hi_above (z := z) h (z.mild g)
  hi_ker_le h g := ker_Hi_below (z := z) h (z.mild g)
  lo_ker_layer h := ker_Lo_layer (z := z) h
  focus_comm h := shrink_sights (z := z) h
  beam_comm h := shine_comm (z := z) h

lemma gauges : Gauges z.press where
  correct f l k hs hp u :=
    ⟨z.trueGlass _ _ f l k, z.true_canon f l k hp hs, z.true_torque l k hp hs u⟩
  sep_surj hs hp l := z.clipHull_surj hp hs z.valid_sep l

end Boat
end OAI.NumberTheory.RankCircuits.Square
