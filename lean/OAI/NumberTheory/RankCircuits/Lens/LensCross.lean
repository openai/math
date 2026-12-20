/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Port
public import OAI.NumberTheory.RankCircuits.Lens.Tiles
public import OAI.NumberTheory.RankCircuits.Rectangle.Symbols

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square
open NSA Growth
set_option synthInstance.maxSize 4096

/-- Regularity of lens thickness/length parameters through g (given alignment). -/
@[trop_unfold] def HitReads (s t : Slot) (g : Scale) :=
  g.Mod s.t ∧ g.Mod s.t⁻¹ ∧
  g.Mod t.t ∧ g.Mod t.t⁻¹ ∧
  g.Mod s.ell⁻¹

namespace HitSide
variable {n : HitSide} {L H : Slot} {p : HPrime}

theorem Reads.hit {g : Scale} (rd : n.Reads L H g) (e : n.Eligible L H p) :
    HitReads (n.low L H p) (n.high L H p) g := by
  rwa [HitReads,e.low_ell,(n.low_sub ..).t,(n.high_sub ..).t]

theorem reads_of_good (n : HitSide) {g : Scale} (l : L.Good g) (h : H.Good g) :
    n.Reads L H g := by
  cases n <;> simp only [Reads,lo_nar,hi_nar] <;> trop

theorem Eligible.pairing (e : n.Eligible L H p) {z : Station}
    (l : z.Live L) (h : z.Live H) (hp : z.Has p) :
    z.Pairing (n.low L H p) (n.high L H p) p 1 := by
  refine ⟨l.mono (n.low_sub ..).le,h.mono (n.high_sub ..).le,hp,?_,?_⟩
  · standardize; decide
  · rw [show p.num^(1 : ℕˢ) = p.num by standardize; exact pow_one _]
    exact e.align.2

end HitSide


namespace Params.Pairing
variable {z : Station} {s t : Slot} {p : HPrime} {k : ℕˢ} (h : z.Pairing s t p k)
include h

theorem align : HitAlign s t (p.num^k) :=
  ⟨by cash [h.left,s.a_pos,t.a_pos],h.left,h.right⟩

theorem good {g : Scale} (hg : g ≤ z.d) (rd : HitReads s t g) :
    s.Good z.d ∧ t.Good z.d := by
  rtrop [h.low.mod,h.high.mod,h.align.ell]

theorem dim_mod : z.d.Mod (hitDim s t p) := by
  rtrop [h.low.mod,h.high.mod,h.has]

theorem dim_inv_mod {g : Scale} (hg : g ≤ z.d) (rd : HitReads s t g) :
    z.d.Mod (hitDim s t p)⁻¹ := by rtrop [h.good hg rd]

end Params.Pairing

namespace Station
open Params Chassis Sheets Plates Trial Factory

/-- Basic conditions for Station aggregate lens estimates. -/
structure LensCross (z : Station) (n : HitSide) (L H : Slot) (S : HFinset hPrimes) :
    Prop extends n.Stencil L H S where
  low : z.Live L
  high : z.Live H
  has : ∀ ⦃p : HPrime⦄, p ∈ S → z.Has p
  reads : n.Reads L H z.d


namespace LensCross
variable {z : Station} {n : HitSide} {L H : Slot} {S : HFinset hPrimes} {p : HPrime}

theorem of_good (st : n.Stencil L H S) (l : L.Good z.u) (h : H.Good z.u)
    (sub : S ⊆ z.primes) : z.LensCross n L H S :=
  ⟨st,z.live l.1,z.live h.1,sub,by rtrop [n.reads_of_good l h]⟩

variable (lc : z.LensCross n L H S)
include lc

theorem goodSlots : L.Good z.d ∧ H.Good z.d :=
  lc.toStencil.good lc.reads lc.low.mod lc.high.mod

theorem pairing (hp : p ∈ S) : z.Pairing (n.low L H p) (n.high L H p) p 1 :=
  (lc.hit hp).pairing lc.low lc.high (lc.has hp)

theorem light_u : z.u.Light S :=
  Scale.light_of_subset lc.has

theorem light_G : z.G.Light S :=
  Scale.light_of_subset lc.has

theorem dim_mod (hp : p ∈ S) :
    z.d.Mod (n.dim L H p) ∧ z.d.Mod (n.dim L H p)⁻¹ :=
  ⟨(lc.pairing hp).dim_mod, (lc.pairing hp).dim_inv_mod le_rfl (lc.reads.hit (lc.hit hp))⟩

end LensCross

end Station
end OAI.NumberTheory.RankCircuits.Square
