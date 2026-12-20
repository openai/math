/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Lens.RadialShare
public import OAI.NumberTheory.RankCircuits.Lens.VLShape

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096

namespace RadialView

section
variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {X : C.Obj}

/-- Price in the expected bracket at the low hit. -/
def LowQuote (P : RadialView X) (g : Scale) (s t : Slot) (p : HPrime)
    (k : ℕˢ) (U : X.Sub) (price : ℝˢ) : Prop :=
  P.Bracket s U g (s.t / t.t) (price / (t.t * p.log / (p.num ^ k)))

/-- Price in the expected bracket at the high hit. -/
def HighQuote (P : RadialView X) (g : Scale) (s t : Slot) (p : HPrime)
    (k : ℕˢ) (U : X.Sub) (price : ℝˢ) : Prop :=
  P.Bracket t U g (t.t / ((p.num ^ k) * s.t)) (price / (s.t * p.log))

end


variable {z : Station} {κC : HX.Sig z.G} {C : HX z.G κC} {X : C.Obj} {P : RadialView X}
variable {g : Scale} {s t L H : Slot} {p : HPrime} {k : ℕˢ} {price : ℝˢ}
variable {m : z.G.R} {U : X.Sub}

theorem LowQuote.hit (q : P.LowQuote g s t p k U price)
    (h : z.Pairing s t p k) (live : z.Live L) (r : s.RadSub L) (size : P.Sized L m)
    (gd : g ≤ z.d) (rd : HitReads s t g) (lock : P.Locked g s U) :
    price - hitDim s t p * P.hlShare s L U ≼ hitDim s t p * (s.ell + s.t / t.t) := by
  have tight := size.tight (by trop [live.mod]) r (by trop) (by trop) lock
  refine tight.estimate q (by trop [h.align.pos]) ?_ (size.hl_bracket live.warm gd r U)
  rw [h.align.dim_low]
  ring

theorem HighQuote.hit (q : P.HighQuote g s t p k U price)
    (h : z.Pairing s t p k) (live : z.Live H) (r : t.RadSub H) (size : P.Sized H m)
    (rd : HitReads s t g) (lock : P.Locked g t U) :
    price - hitDim s t p * P.lenShare t U ≼ hitDim s t p * (t.ell + t.t / ((p.num ^ k) * s.t)) := by
  have tight := size.tight (by trop [live.mod]) r (by trop [h.align.ell]) (by trop) lock
  exact tight.estimate q (by trop) (by rw [hitDim]; ring) (size.len_bracket t U g)


theorem LowQuote.len_hit (q : P.LowQuote g s t p k U price)
    (h : z.Pairing s t p k) (live : z.Live L) (r : s.RadSub L) (size : P.Sized L m)
    (rd : HitReads s t g) (lock : P.Locked g s U) :
    price - hitDim s t p * P.lenShare s U ≼ hitDim s t p * (s.ell + s.t / t.t) := by
  have tight := size.tight (by trop [live.mod]) r (by trop) (by trop) lock
  refine tight.estimate q (by trop [h.align.pos]) ?_ (size.len_bracket s U g)
  rw [h.align.dim_low]; ring

end RadialView


namespace Station
open Params Chassis Sheets Plates Trial Factory
section
variable (z : Station) (g : Scale) (n : HitSide) (L H : Slot) (S : HFinset hPrimes)
variable {κC : HX.Sig z.G} {C : HX z.G κC} {X : C.Obj} (P : RadialView X) (U : X.Sub) (f : HPrime → z.G.R)

/-- Bracket data supporting a low reading of the aggregate. -/
structure LowRead : Prop where
  cross : z.LensCross n L H S
  gd : g ≤ z.d
  reads : n.Reads L H g
  sized : ∃ m, P.Sized L m
  split : n = .hi → P.Split g U
  prices : ∀ ⦃p : HPrime⦄, p ∈ S →
    P.LowQuote g (n.low L H p) (n.high L H p) p 1 U (f p).val
  legal : Legal f

/-- Bracket data supporting a high reading of the aggregate. -/
structure HighRead : Prop where
  cross : z.LensCross n L H S
  gd : g ≤ z.d
  reads : n.Reads L H g
  sized : ∃ m, P.Sized H m
  split : n = .lo → P.Split g U
  prices : ∀ ⦃p : HPrime⦄, p ∈ S →
    P.HighQuote g (n.low L H p) (n.high L H p) p 1 U (f p).val
  legal : Legal f

end

end Station
end OAI.NumberTheory.RankCircuits.Square
