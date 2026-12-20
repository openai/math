/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Compass
public import OAI.NumberTheory.RankCircuits.Por.Grove

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Collision
open NSA HX HX.Obj Growth
set_option synthInstance.maxSize 4096


open Square Igneous Freeze VF ScaleSeq Por Assembly Window Stairs

variable [PlaceAPI]
variable {z : Archive} {F : Cab z} {ξ ε : ℝˢ} (R : Compass F ξ ε)

structure Session (R : Compass F ξ ε) (r : Grove) : Prop where
  hp : r.prime ∈ airspace z
  well : r.Well ξ

namespace Compass

variable {s : Slot}
include R

lemma live (h : Sector ξ ε s) : z.main.Live s := by trop [R.tangent]

lemma good (h : Sector ξ ε s) : s.Good (QS 10000) := by trop [R.arc,R.tangent]

lemma lightBar {d : ℝˢ} (h : Size d ε) :
    0 < z.main.G.res d ∧ z.main.G.res d ≤ z.main.G.res z.main.bar := by rtrop [R.tangent]

abbrev car (h : Sector ξ ε s) := R.table.cold.car h

end Compass

namespace Session
variable {R} {r : Grove} (S : Session R r)
include S

abbrev hot := R.table.hot r S.hp S.well
abbrev vane := S.hot.vane

variable {i j : ℤ} {s t : Slot}

lemma zone : r.Zone := S.well.zone R.arc.2.1
lemma sector (h : r.Tag ε i s) : Sector ξ ε s := h.sector S.well
lemma live (h : r.Tag ε i s) : z.main.Live s := R.live (S.sector h)

lemma pairing (hs : r.Tag ε i s) (ht : r.Tag ε j t) (ij : i < j) :
    z.main.Pairing s t r.p (std (j-i).toNat) :=
  hs.pairing ht ij S.zone (by trop [R.tangent]) z

end Session
end OAI.NumberTheory.RankCircuits.Collision
