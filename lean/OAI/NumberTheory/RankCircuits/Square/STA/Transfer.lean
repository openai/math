/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Twist

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj Yard Curve Curve.Bundle

set_option synthInstance.maxSize 4096

open scoped CastFees

namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)
  {s t : Slot} {x y : ℝˢ} {p : HPrime} {M N : Swatch}

/-- For any cold map between slots, at fixed widths, a budget
with arbitrary (worn) modes is still valid in all modes where
the map specialises at all retained primes. -/
theorem slot_transfer (hs : z.Live s) (ht : z.Live t)
    {M' N' : Swatch} {f} {c : ℝˢ}
    (h : (z.slot s x M).Budget z.u (z.slot t y N) f c)
    (hc : z.r.Mod c)
    (hm : z.Worn M) (hn : z.Worn N)
    (hm' : z.Worn M') (hn' : z.Worn N')
    (k : ∀ p, z.Has p → ∃ g, (z.slot s x M').Spec (z.slot t y N') p f g) :
    (z.slot s x M').Budget z.u (z.slot t y N') f c := by
  obtain ⟨P,hp,p,p'⟩ := common_lower s hm hm'
  obtain ⟨Q,hq,q,q'⟩ := common_upper t hn hn'
  have a := (z.slot_shrink hs x hp hm p).bill
  have b := (z.slot_shrink ht y hn hq q).bill
  have g := b.comp (h.comp a)
  rw [Hom.comp_id,Hom.id_comp,zero_add,add_zero] at g
  exact g.refine hc (z.slot_shrink hs x hp hm' p') (z.slot_shrink ht y hn' hq q') k

end Station
end OAI.NumberTheory.RankCircuits.Square
