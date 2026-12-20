/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Passage
public import OAI.NumberTheory.RankCircuits.Square.STA

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable [PlaceAPI] {z : Station} {s : Slot}

namespace Fixture

/-- Local automatic flight away from `z.q` on the default swatch. -/
theorem flies_base (a : Fixture z) {p : HPrime} (hne : p ≠ z.q)
    {A} (ha : z.OkLocal (p := p) A) (s : Slot) :
    z.Flies s p (a.base p) (a.base p) A := by
  by_cases hr : z.k.Ram p
  · apply z.flies_sep ha le_rfl _ le_rfl s
    rw [a.base_at,ite_eq_left (show p ≠ z.q ∧ z.k.Ram p from ⟨hne,hr⟩)]
    split
    · exact Mode.shape_max _
    · exact le_rfl
  · exact z.flies_coherent ha (z.coherent_unram hr _) le_rfl le_rfl s

theorem route_base (a : Fixture z) {A} (ha : z.OkB A)
    (h : z.FliesB s z.q .canon .canon A) : z.Route s a.base a.base A := by
  intro p _
  by_cases e : p = z.q
  · rw [e,a.base_q]
    exact h
  · exact a.flies_base e (ha.okLocal _) _

end Fixture

namespace Setup

variable (k : Setup z)

theorem flies_coat {p : HPrime} (hne : p ≠ z.q)
    {A} (ha : z.OkLocal (p := p) A) (s : Slot) :
    z.Flies s p (k.coat p) (k.coat p) A := by
  rw [coat,pad,Swatch.twist_at]
  split
  · exact z.twist_flies (k.flies_base hne ha _) _
  · exact k.flies_base hne ha _

theorem route_coat {A} (ha : z.OkB A)
    (h : z.FliesB s z.q .canon .canon A) : z.Route s k.coat k.coat A :=
  (k.route_base ha h).twist _ _

theorem slot_br {x y M N A} (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : k.Ready M) (hn : k.Ready N)
    (ha : z.OkB A) (w : x + z.htB A ≤ₐ[z.u.v] y) (h : z.Route s M N A) :
    (k.slot s x M).Budget z.u (k.slot s y N) (z.br s A) (6 * z.tax s) :=
  k.copy_bill (k.compatible_br (by trop) x y hm hn
    (by trop [z.priceB_le ha]) (fun p hp => h p hp.has))
    (z.slot_br hs hx hy hm.worn hn.worn ha w h) (by trop)

end Setup

end OAI.NumberTheory.RankCircuits.SQ
