/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.STA.Plateau
public import OAI.NumberTheory.RankCircuits.NSA.Transport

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

open Classical Terrace

/-- Slot bundle at an archimedean width and global swatch. -/
def slot (s : Slot) (x : ℝˢ) (M : Swatch) :
    z.curve.Bundle (z.X s) (fun p => z.Y s p (M p)) :=
  if hs : z.Live s then (view z hs x).deck M
  else transport (z.curve.Bundle (z.X s))
    (funext fun p => (z.Y_off hs p (M p)).symm) (z.sec s.mu)

/-- Slot intercept (volume at zero width in canonical mode, through u). -/
def intercept (s : Slot) : z.G.R :=
  if hs : z.Live s then ((here_peak z s).ticket hs).rent else 0

@[legal] theorem legal_slot : Legal z.slot := by unfold slot; legal
@[legal] theorem legal_intercept : Legal z.intercept := by unfold intercept; legal

theorem slot_eq (hs : z.Live s) (x : ℝˢ) (M : Swatch) :
    z.slot s x M = (view z hs x).deck M := dite_eq_left hs

theorem intercept_lower (hs : z.Live s) :
    -(s.mu * s.nu) ≤ₐ[z.r.v] z.intercept s := by
  rw [intercept,dite_eq_left hs]; exact Ticket.rent_lower _

theorem intercept_upper (hs : z.Live s) :
    z.intercept s ≤ z.G.res (z.K0 * s.self) := by
  rw [intercept,dite_eq_left hs]; exact Ticket.rent_upper _

theorem slot_vol (hs : z.Live s) (hx : z.u.Mod x) (hm : z.Worn M) :
    (z.slot s x M).vol =ₐ[z.u.v] z.intercept s + x * s.nu + z.index s M := by
  rw [z.slot_eq hs,intercept,dite_eq_left hs]
  have h := (view z hs x).vol hm
  have e : widen z s x - z.fare z.q (offset z s) = x := by
    rw [widen_at z s hx,add_sub_cancel_left]
  rw [e] at h
  rtrop -triggers only [h, rent z hs x,z.gaps]

theorem slot_vol_canon (hs : z.Live s) (hx : z.u.Mod x) :
    (z.slot s x .canon).vol =ₐ[z.u.v] z.intercept s + x * s.nu := by
  simpa [z.index_canon hs] using z.slot_vol hs hx z.worn_canon

theorem slot_arrow_ev (hs : z.Live s) (hx : z.Width x) (hy : z.u.Mod y)
    (h : x ≤ₐ[z.sharp.v] y) :
    (z.sec x).Arrow (z.slot s y .canon) (z.ev s x) (fun p => z.ey s p x) := by
  rw [z.slot_eq hs]
  apply Ticket.arrow_ev _ hx
  rw [widen_at z s hy]
  trop

theorem slot_arrow_ver (hs : z.Live s) (hx : z.u.Mod x) (hy : z.u.Mod y)
    (hm : z.Worn M) (hn : z.Worn N) {A} (ha : z.OK A)
    (h : x + z.ht A ≤ₐ[z.sharp.v] y)
    (k : ∀ p, z.Has p → z.FliesV s p (M p) (N p) A) :
    (z.slot s x M).Arrow (z.slot s y N) (z.ver s A)
      (fun p => z.verY s p (M p) (N p) A) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  refine Ticket.arrow_ver _ _ hm hn ha ?_ k
  rw [widen_at z s hx,widen_at z s hy]
  trop

theorem slot_shrink (hs : z.Live s) (x : ℝˢ)
    (hm : z.Worn M) (hn : z.Worn N) (h : z.Under s M N) :
    (z.slot s x N).Shrink (z.slot s x M) (fun p => z.changeY s p (M p) (N p)) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  exact Ticket.shrink _ hm hn h

theorem slot_spec_ev (hs : z.Live s) (hp : z.Has p)
    (hx : z.Width x) (y : ℝˢ) :
    (z.sec x).Spec (z.slot s y .canon) p (z.ev s x) (z.ey s p x) := by
  rw [z.slot_eq hs]
  exact Ticket.spec_ev _ hx hp

theorem slot_spec_res (hs : z.Live s) (ht : t ≤ s) (hp : z.Has p)
    (x y : ℝˢ) (hm : z.Valid (M p)) :
    (z.slot s x M).Spec (z.slot t y M) p (z.res s t) (z.resY s t p (M p)) := by
  rw [z.slot_eq hs,z.slot_eq (hs.mono ht)]
  exact Ticket.spec_res _ _ ht hp hm

theorem slot_spec_id (hs : z.Live s) (hp : z.Has p)
    (x y : ℝˢ) (hm : z.Valid (M p)) :
    (z.slot s x M).Spec (z.slot s y M) p (Hom.id _) (Hom.id _) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  exact Ticket.spec_id _ _ hp hm

theorem slot_spec_change (hs : z.Live s) (hp : z.Has p) (x y : ℝˢ)
    (hm : z.Valid (M p)) (hn : z.Valid (N p)) (h : z.Sub s p (M p) (N p)) :
    (z.slot s x M).Spec (z.slot s y N) p (Hom.id _) (z.changeY s p (M p) (N p)) := by
  rw [z.slot_eq hs,z.slot_eq hs]
  simpa only [Hom.comp_id] using
    ((view z hs y).spec_sub (M := M) (N := N) hp hm hn h).comp
      ((view z hs x).spec_id (view z hs y) hp hm)

end Station
end OAI.NumberTheory.RankCircuits.Square
