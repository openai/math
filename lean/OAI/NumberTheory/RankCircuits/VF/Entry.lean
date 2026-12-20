/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.Passage

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Fixture

open NSA Growth Square Square.Curve HX HX.Obj

set_option synthInstance.maxSize 4096

variable {z : Station} (a : Fixture z) {s : Slot}

lemma sec_base (h : s.Mod z.u) :
    (z.sec s.mu).Budget z.u (z.slot s 0 a.base) (Hom.id _) (s.mu * s.nu) := by
  have l : z.Live s := by trop
  have m : z.u.Mod s.mu := by trop
  have u := (z.slot_shrink l 0 z.worn_canon a.worn_base (a.under_base s)).bill
  have v := z.slot_price_width l m z.u.mod_zero z.worn_canon
  have e := z.slot_ev h l.mu m (by trop)
  rw [z.ev_self l] at e
  rw [sub_zero,max_eq_right s.mu_pos.le] at v
  simpa only [Hom.id_comp,zero_add,add_zero] using (u.comp v).comp e

lemma base_sec (h : s.Mod z.u) :
    (z.slot s 0 a.base).Budget z.u (z.sec s.mu) (Hom.id _) (a.tax s) := by
  have l : z.Live s := by trop
  have m : z.u.Mod s.mu := by trop
  have v := z.slot_width h z.u.mod_zero m z.worn_canon (AlmostLE.of_le s.mu_pos.le)
  have b := a.bill_canon l z.u.mod_zero
  rw [a.tax_add,add_comm]
  simpa only [Hom.id_comp,add_zero] using (z.slot_critical h).comp (v.comp b)

lemma vol_tax (s : Slot) : s.mu * s.nu ≤ a.tax s := by
  rw [a.tax_add]
  trop only [z.tax_covers s,s.self_bounds,z.bound_K0]

end OAI.NumberTheory.RankCircuits.SQ.Fixture
