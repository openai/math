module
public import OAI.NumberTheory.ShaFiniteness.Initial.Pair
public import OAI.NumberTheory.ShaFiniteness.Initial.ForkRate
public import OAI.NumberTheory.ShaFiniteness.Initial.TileBoard

/-!
# The old slot plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.Square NSA Growth HX Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096
open Play (lip)

namespace World
variable (u : World) {s t : Stamp}

theorem res_inter (h : t ≤ s) :
    (u.tile s).board.Inter (u.tile t).board (u.res s t) :=
  fun _ _ => u.res_act h (u.d.rat_lift (u.d.rat_pow ..))

/-- Radial calibration principle, also for cuts. -/
theorem radial (X : ∀ s, (u.tile s).obj.Cut) (r : ℝ)
    (st : ∀ s, (u.tile s).board.Stable (X s))
    (l : ∀ s, len (X s) = s.width * r)
    (send : ∀ {s t}, t ≤ s → (u.res s t).map (X s) ≤ X t)
    (s) : (u.tile s).board.Cal (X s) := by
  refine Board.calibrate (fun s => (u.tile s).board) X r st l ?_ s
  intro s t v h i
  refine Board.rate_pair (u.res_inter h.lower) (u.res_inter h.upper)
    (u.spec h.lower 0 0 i) (u.spec h.upper 0 0 i) (u.rhot_pair h i)
    ?_ (send h.lower) (send h.upper) ?_ (st s) (st t) (st v)
  · change (u.tile s).obj.vol = (u.tile t).obj.vol + (u.tile v).obj.vol
    rw [Tile.volume,Tile.volume,Tile.volume,h.width]
  · change len (X s) = len (X t) + len (X v)
    rw [l,l,l,h.width,add_mul]

def old (s : Stamp) : Plate u.d u.W s where
  toBoard := (u.tile s).board
  calibrated := u.radial (fun _ => ⊤) 1 (fun t => (u.tile t).board.stable_top)
    (fun t => by rw [mul_one]; exact (u.tile t).volume)
    (fun _ => le_top) s
  fee_id w w' := by
    rw [show (u.tile s).board.obj.vol = s.width from (u.tile s).volume,s.rate_mul]
    exact (u.tile s).fee_id w w'
  fee_pow := (u.tile s).olden.power
  pow_other := (u.tile s).olden.pow_other
  le_enf := (u.tile s).le_enf
  ram := (u.tile s).ram

end OAI.NumberTheory.ShaFiniteness.Init.World
