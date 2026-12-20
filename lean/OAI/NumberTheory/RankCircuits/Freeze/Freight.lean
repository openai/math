/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Freeze.FrostCost

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square.Station
open NSA Growth HX HX.Obj Curve


open scoped Square.CastFees

set_option synthInstance.maxSize 4096

namespace Freight

section
variable {G σ : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X : C.Obj} {X' : HPrime → H.Obj} [C.Compact] [W.Graded]

theorem turn {a : W.Bundle X X'} {f : X ⟶ₕ X} {c}
    (hf : f.Bijective) (h : a.Budget σ a f c) :
    a.Budget σ a (f.inv hf) c := by
  simpa using h.inverse (f.inv hf) (by ext; simp) (by ext; simp)
end

end Freight


/-- Uniform pole bound across widths and swatches. -/
structure Freight (z : Station) (s : Slot) (f : z.X s ⟶ₕ z.X s) (c : ℝˢ) : Prop where
  raw {x M} : z.u.Mod x → z.Worn M →
    (z.slot s x M).Budget z.u (z.slot s x M) f c
  sq (k : SQ.Setup z) {x M} : z.u.Mod x → k.Ready M →
    (k.slot s x M).Budget z.u (k.slot s x M) f c

namespace Freight

variable {z : Station} {s : Slot} {f g : z.X s ⟶ₕ z.X s} {c d : ℝˢ}

theorem comp (b : z.Freight s g d) (a : z.Freight s f c) :
    z.Freight s (g.comp f) (c+d) where
  raw hx hm := (b.raw hx hm).comp (a.raw hx hm)
  sq k _ _ hx hm := (b.sq k hx hm).comp (a.sq k hx hm)

theorem inv (a : z.Freight s f c) (hf : f.Bijective) :
    z.Freight s (f.inv hf) c where
  raw hx hm := turn hf (a.raw hx hm)
  sq k _ _ hx hm := turn hf (a.sq k hx hm)

theorem pure (b : z.Freight s (g.comp f) c) (hg : g.Bijective) (a : z.Freight s g 0) :
    z.Freight s f c := by
  have h := (a.inv hg).comp b
  rwa [← Hom.comp_assoc,show (g.inv hg).comp g = Hom.id _ by ext; simp,Hom.id_comp,add_zero] at h

theorem relax (b : z.Freight s f c) (h : c ≤ₐ[z.u.v] d) :
    z.Freight s f d where
  raw hx hm := (b.raw hx hm).relax h
  sq k _ _ hx hm := (b.sq k hx hm).relax h

variable {r : ℝˢ}

theorem ver (hs : s.Mod z.u) {A} (ha : z.OK A)
    (hr : 0 ≤ r) (mr : z.u.Mod r) (h : z.ht A ≤ₐ[z.u.v] r) :
    z.Freight s (z.ver s A) (r*s.nu) where
  raw {x M} hx hm := by
    have y : z.u.Mod (x + r) := by trop
    have a := z.slot_ver hs hx y hm hm ha (by trop) (fun _ _ => ha.flies ..)
    simpa [max_eq_right hr] using (z.slot_price_width (by trop) y hx hm).comp a
  sq k {x M} hx hm := by
    have y : z.u.Mod (x + r) := by trop
    have a := k.slot_ver hs hx y hm hm ha (by trop) (fun _ _ => ha.flies ..)
    simpa [max_eq_right hr] using (k.slot_price_width hs y hx hm).comp a

theorem br [PlaceAPI] (hs : s.Mod z.u) {A} (ha : z.OkB A)
    (hr : 0 ≤ r) (mr : z.u.Mod r) (h : z.htB A ≤ₐ[z.u.v] r) :
    z.Freight s (z.br s A) (z.frostFee s + r*s.nu) where
  raw {x M} hx hm := by
    have y : z.u.Mod (x + r) := by trop
    have a := z.slot_frost hs hx y hm ha (by trop)
    simpa [max_eq_right hr] using (z.slot_price_width (by trop) y hx hm).comp a
  sq k {x M} hx hm := by
    have y : z.u.Mod (x + r) := by trop
    have a := k.slot_frost hs hx y hm ha (by trop)
    simpa [max_eq_right hr] using (k.slot_price_width hs y hx hm).comp a

theorem denom (hs : s.Mod z.u) {b} (hb : z.OK (z.scalar b)) (nb : b ≠ 0)
    (cb : z.ht (z.scalar b) ≤ₐ[z.u.v] 0)
    (a : z.Freight s ((z.ver s (z.scalar b)).comp f) c) : z.Freight s f c :=
  a.pure (z.ver_scalar_bijective (by trop) (by trop [z.price_le hb]) nb)
    (by simpa using Freight.ver hs hb le_rfl (by trop) cb)

end Freight
end OAI.NumberTheory.RankCircuits.Square.Station
