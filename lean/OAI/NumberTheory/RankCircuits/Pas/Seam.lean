/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Cab

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits
open NSA Growth ScaleSeq Square Igneous Freeze HX HX.Obj VF
set_option synthInstance.maxSize 4096

namespace Assembly.Cab
variable [PlaceAPI] {z : Archive} (F : Cab z)



structure PAS : Prop where
 /-- Group law through `Q 1300`, including wide slots. -/
 compose {s : Slot} {p : HParam} {x y : ℝˢ}
   (hs : s.Good gS) (hp : NS p)
   (hx : x ≼ₐ[Q 20000000] 1) (hy : y ≼ₐ[Q 20000000] 1) :
   (F.glide s x • F.move s y p).nd (F.move s (x+y) p) ≺ₐ[z.main.G.res (Q 1300)] 1
 /-- Sharp upper. -/
 upper {s : Slot} {p q : HParam}
   (hs : s.Good gS) (narrow : s.ell ≺ 1)
   (hp : NS p) (hq : NS q) :
   (F.orbit s p).nd (F.orbit s q) ≤ₐ[2] z.main.G.res (HParam.ρ (std z.rankR) p q)
 /-- Monotonicity for thickening the same band. -/
 thicker {s t : Slot} {p q : HParam}
   (hs : s.Good gS) (ht : t.Good gS) (ha : s.a = t.a) (hb : s.b = t.b)
   (narrow : s.ell ≺ 1) (thicker : s.t ≤ t.t)
   (hp : NS p) (hq : NS q) :
   (F.orbit s p).nd (F.orbit s q) ≤ₐ[2] (F.orbit t p).nd (F.orbit t q)
