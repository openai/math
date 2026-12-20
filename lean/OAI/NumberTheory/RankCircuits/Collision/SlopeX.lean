/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Session
public import OAI.NumberTheory.RankCircuits.Collision.Silent

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Assembly Por Stairs

variable {ξ ε x : ℝˢ} {s : Slot}

lemma sector_thin (h : Sector ξ ε s) (p : StairFrac x) (e : 1 ≼ x) :
    Sector ξ ε (s.thin x) := by
  rw [Sector, Slot.a, Slot.ell, s.thin_t p,s.thin_I]
  change Size s.a 1 ∧ Size s.ell ξ ∧ _
  trop

lemma tag_thin {r : Grove} {i} (h : r.Tag ε i s) (p : StairFrac x) (e : 1 ≼ x) :
    r.Tag ε i (s.thin x) := by
  rw [Grove.Tag, Slot.a, Slot.b, s.thin_t p, s.thin_I]
  exact ⟨h.1,h.2.1,by trop⟩

namespace Compass
open Igneous Freeze
variable [PlaceAPI]
variable {z : Archive} {F : Cab z} (R : Compass F ξ ε)

def slopeX (h : Sector ξ ε s) : Slope (z.main.X s) where
  tail := z.main.suffixX s
  legal := by legal
  nested := z.main.suffixX_nested (R.live h)
  fair := z.main.suffixX_dim (R.live h)

lemma slopeX_flag (h : Sector ξ ε s) :
    (R.slopeX h).flag = z.main.rampX s := rfl


lemma tickX (h : Sector ξ ε s) (k : Sector ξ ε (s.thin x)) :
    (R.slopeX h).Tick (R.car h) x (R.car k) (z.main.res s (s.thin x)) where
  passes := R.table.cold.res h k (s.thin_I x) (s.thin_le x)
  ker := rfl
  law := (R.table.cold.law _).trans (R.table.cold.law _).symm

lemma silentX (h : Sector ξ ε s) : (R.slopeX h).Silent (R.car h) :=
  Slope.silent _ _ fun _ p e => ⟨_,_,_,R.tickX h (sector_thin h p e)⟩

end Compass
end OAI.NumberTheory.RankCircuits.Collision
