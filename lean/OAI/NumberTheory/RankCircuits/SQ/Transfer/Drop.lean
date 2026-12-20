/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Bill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

open scoped Square.CastFees

variable {z : Station} (k : Setup z)

/-- Drop into the slot: evaluate on a section, shift and shrink. -/
def drop (s : Slot) (e : ℕˢ) (x : ℝˢ) : z.V x ⟶ₕ z.X s :=
  (z.ver s (z.powMat k.p₀ (-(e : ℤˢ)))).comp (z.ev s x)

/-- Local drop, through ey to canonical first. -/
def dropY (s : Slot) (e : ℕˢ) (p : HPrime) (x : ℝˢ) :
    z.Vy x p ⟶ₕ z.Y s p (k.pad e p) :=
  (z.verY s p .canon (k.pad e p) (z.powMat k.p₀ (-(e : ℤˢ)))).comp (z.ey s p x)

@[legal] theorem drop_legal_pad : Legal k.pad := by unfold pad; legal
@[legal] theorem legal_drop : Legal k.drop := by unfold drop; legal
@[legal] theorem legal_dropY : Legal k.dropY := by unfold dropY; legal

variable {s : Slot} {e : ℕˢ} {x y : ℝˢ}

theorem drop_budget (hs : s.Mod z.u) (he : z.u.Mod (z.fare k.p₀ e))
    (hx : z.Width x) (hy : z.u.Mod y) (h : x ≤ₐ[z.u.v] y + z.fare k.p₀ e) :
    (z.sec x).Budget z.u (z.slot s y (k.pad e)) (k.drop s e x) 0 := by
  have g := z.slot_ev hs hx (by trop) h
  have w := (z.slot_shrink (by trop) _ z.worn_canon k.worn_base (k.under_base s)).bill.comp g
  rw [Hom.id_comp, add_zero] at w
  have d := (z.slot_twist (e := -(e : ℤˢ)) hs k.has₀
    (by trop) hy k.worn_base (by rw [Station.fare_neg_exp]; xtrop)).comp w
  rw [add_zero] at d
  exact d

theorem drop_route (s : Slot) (e : ℕˢ) {p} (hp : z.Has p) :
    z.FliesV s p .canon (k.pad e p) (z.powMat k.p₀ (-(e : ℤˢ))) := by
  refine z.flies_from_sub ?_ (k.under_base s p hp)
  rw [pad, Swatch.twist_at]
  split
  · subst p
    apply z.flies_twist
  · apply z.fliesV
    apply z.integralAt_powMat_other
    exact Ne.symm ‹_›

theorem drop_spec (hs : z.Live s) (he : z.d.Mod (z.fare k.p₀ e))
    (hx : z.Width x) (y) {p} (hp : z.Has p) :
    (z.sec x).Spec (z.slot s y (k.pad e)) p (k.drop s e x) (k.dropY s e p x) :=
  (z.slot_spec_ver (M := .canon) (N := k.pad e) hs hp x y z.valid_canon
    ((k.ready_pad e he).worn p hp) (by trop) (k.drop_route s e hp)).comp
    (z.slot_spec_ev hs hp hx x)

theorem drop_act_int (i : k.Rix) (d) :
    z.k.IntegralAt (k.prime i) (z.powMat k.p₀ d) :=
  z.integralAt_powMat_other (fun h : k.p₀ = k.prime i => k.near₀ (h.symm ▸ k.distant i)) _

theorem drop_eye (hs : z.Live s) (he : z.d.Mod (z.fare k.p₀ e))
    (hx : z.Width x) (i) :
    (k.tuned s i (k.pad e (k.prime i))).comp (k.dropY s e (k.prime i) x) =
      (k.act s i (z.powMat k.p₀ ((k.offset : ℤˢ) - e))).comp
        ((k.hi s i).comp (z.ey k.B (k.prime i) x)) := by
  unfold dropY
  rw [(k.ready_pad e he).canon (k.distant i), k.tuned_canon hs i, Hom.comp_assoc,
    ← Hom.comp_assoc (k.lo s i), ← k.act_lo hs (k.drop_act_int i _),
    Hom.comp_assoc, ← Hom.comp_assoc,
    ← k.act_mul s (k.drop_act_int i _) (k.drop_act_int i _),
    k.lo_ey hs hx i, sub_eq_add_neg, z.powMat_add]

theorem drop_eye_offset (hs : z.Live s) (hx : z.Width x) (i) :
    (k.eye s k.coat i).comp (k.dropY s k.offset (k.prime i) x) =
      (k.hi s i).comp (z.ey k.B (k.prime i) x) := by
  apply (k.drop_eye (e := k.offset) hs (by trop) hx i).trans
  rw [sub_self, z.powMat_zero, k.act_one, Hom.id_comp]

end OAI.NumberTheory.RankCircuits.SQ.Setup
