module
public import OAI.NumberTheory.ShaFiniteness.Initial.Old
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Done

/-!
# Rebound slot plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

/-- Choosing a thick slot and dressing through restriction. -/
structure World.Wrap (u : World) (s : Stamp) where
  thick : Stamp
  le : s ≤ thick
  dress : (u.old thick).Dress (u.old s) (u.res thick s)
  upper : (dress.plate.can 0).mass ≤ 6 * ceiling u.κ s

structure Cutting extends World where
  wrap (s) : toWorld.Wrap s

namespace Cutting
variable (u : Cutting) {s t : Stamp}

def plate (s) : Plate u.d u.W s := (u.wrap s).dress.plate

theorem volume (s) : (u.plate s).obj.vol = s.width := (u.tile s).volume

theorem full (s) : (u.plate s).Full := (u.wrap s).dress.full

theorem upper (s w) :
    ((u.plate s).can w).mass ≤ w * s.nu + 6 * ceiling u.κ s := by
  rw [(u.plate s).mass_width 0 w, Plate.capacity, u.volume, s.rate_mul, sub_zero]
  rw [add_comm _ (w * s.nu)]
  exact add_le_add le_rfl (u.wrap s).upper

theorem rsync (h : t ≤ s) (w w' v) :
    ((u.plate s).can w).Sync ((u.plate t).can w') (u.res s t) v (u.rhot s t v) :=
  WC.Bundle.Sync.recoat
    (A := (u.tile s).can w) (B := (u.tile t).can w')
    (a := (u.plate s).coat w) (b := (u.plate t).coat w')
    (u.spec h w w' v).sync
    ((u.wrap s).dress.spec w v).sync
    ((u.wrap t).dress.inv w' v).sync

end OAI.NumberTheory.ShaFiniteness.Init.Cutting
