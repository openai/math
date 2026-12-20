/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Pole
public import OAI.NumberTheory.RankCircuits.SQ.Other
public import OAI.NumberTheory.RankCircuits.Square.STA.Transfer

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.SQ.Setup

open Growth NSA Tally HX HX.Obj Square Square.Curve
open scoped Classical

set_option synthInstance.maxSize 4096

variable {z : Station} (k : Setup z)

open scoped Square.CastFees

variable {s : Slot} {x y : ℝˢ} {M N : Swatch}

/-- Transfer any bounded budget along sensor compatibility. -/
theorem copy_bill {t : Slot} {f : z.X s ⟶ₕ z.X t}
    {σ : Scale} {c : ℝˢ} (hf : (k.label s x M).Compatible (k.label t y N) f)
    (b : (z.slot s x M).Budget σ (z.slot t y N) f c) (hc : z.r.Mod c) :
    (k.slot s x M).Budget σ (k.slot t y N) f c := by
  have e : (k.slot s x M).pole (k.slot t y N) f =ₐ[z.r.v]
      (z.slot s x M).pole (z.slot t y N) f :=
    hf.pole (b.afford hc)
  exact ⟨b.1, by rtrop only [b,e]⟩

theorem slot_price_width (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : k.Ready M) :
    (k.slot s x M).Budget z.u (k.slot s y M) (Hom.id _) (max 0 (x-y) * s.nu) :=
  k.copy_bill (k.compatible_id (by trop) x y hm hm)
    (z.slot_price_width (by trop) hx hy hm.worn) (by trop)

theorem slot_width (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : k.Ready M) (h : x ≤ₐ[z.u.v] y) :
    (k.slot s x M).Budget z.u (k.slot s y M) (Hom.id _) 0 :=
  k.copy_bill (k.compatible_id (by trop) x y hm hm)
    (z.slot_width hs hx hy hm.worn h) (by trop)

theorem slot_ver (hs : s.Mod z.u) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : k.Ready M) (hn : k.Ready N) {A} (ha : z.OK A)
    (h : x + z.ht A ≤ₐ[z.u.v] y)
    (hf : ∀ p, z.Has p → z.FliesV s p (M p) (N p) A) :
    (k.slot s x M).Budget z.u (k.slot s y N) (z.ver s A) 0 := by
  have b := z.slot_ver hs hx hy hm.worn hn.worn ha h hf
  exact k.copy_bill (k.compatible_ver (by trop) x y hm hn
    (by trop [z.price_le ha]) (fun p hp => hf p hp.has)) b (by trop)

variable {p : HPrime} {e : ℤˢ}

theorem compatible_power (hs : z.Live s) (x y) (hm : k.Ready M) (hn : k.Ready N)
    (hp : ¬ k.Remote p) (he : z.d.Mod (z.fare p e)) :
    (k.label s x M).Compatible (k.label s y N) (z.ver s (z.powMat p e)) := by
  refine k.compatible_ver hs x y hm hn (by trop only [he]) ?_
  intro q hq
  rw [hm.canon hq,hn.canon hq]
  exact z.fliesV (z.integralAt_powMat_other (by rintro rfl; exact hp hq) _) _ _

theorem slot_twist (hs : s.Mod z.u) (hp : z.Has p) (hne : ¬ k.Remote p)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : k.Ready M) (h : x + z.fare p e =ₐ[z.u.v] y) :
    (k.slot s x M).Budget z.u (k.slot s y (M.twist p e))
      (z.ver s (z.powMat p e)) 0 := by
  have hn := hm.twist hne (e := e) (by trop)
  exact k.copy_bill (k.compatible_power (by trop) x y hm hn hne (by trop))
    (z.slot_twist hs hp hx hy hm.worn h) (by trop)

theorem slot_twist_back (hs : s.Mod z.u) (hp : z.Has p) (hne : ¬ k.Remote p)
    (hx : z.u.Mod x) (hy : z.u.Mod y) (hm : k.Ready M) (h : x + z.fare p e =ₐ[z.u.v] y) :
    (k.slot s y (M.twist p e)).Budget z.u (k.slot s x M)
      (z.ver s (z.powMat p (-e))) 0 := by
  have hn := hm.twist hne (e := e) (by trop)
  exact k.copy_bill (k.compatible_power (by trop) y x hn hm hne
      (by unfold Params.fare; rw [hintCast_neg]; trop))
    (z.slot_twist_back hs hp hx hy hm.worn h) (by trop)

end OAI.NumberTheory.RankCircuits.SQ.Setup
