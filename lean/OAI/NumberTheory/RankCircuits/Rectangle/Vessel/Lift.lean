/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Basket
public import OAI.NumberTheory.RankCircuits.Rectangle.Vessel.Port

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {s t : Slot} {a b : Mode}
variable (hp : z.Has p) (hs : z.Live s)
variable {q : ℕˢ} (hq : z.Seat q)
variable (ha : z.Valid a) (hb : z.Valid b)

variable {X Y : z.Stage} {U : X.Sub} {r c d : z.Pen p}
include hp hs hq ha

/-- Mount a square ending at a basket. -/
lemma drain_square
    {f : X.obj ⟶ₕ (z.hull₂ s p).obj} {π : U.obj ⟶ₕ Y.obj} {g : Y.obj ⟶ₕ (z.hull s p a).obj}
    {K L M : z.soil p}
    (m : Marks X U K)
    (up : Paints X (z.hull₂ s p) f (z.baseboard s) r)
    (down : Paints (X.sub U) Y π L c)
    (bot : Plot Y (z.hull s p a) g L M (z.stern s a) (z.bowtop s a) d)
    (send : r.Sends K (z.winch q ◃ z.bowtop s a))
    (eq : (z.winch q)⁻¹.pen*r = d*c) :
    Mounts f g π (z.drain s p q a) := by
  have plot := z.plot_drain hp hs hq ha
  have i := up.maps m (z.marks_basket hp hs hq ha) plot.source.le send
  exact ⟨i,(plot.paints.comp (up.subMap i) plot.low).eq_same
    (bot.paints.comp down bot.low) plot.target eq⟩

include hb

lemma drain_mount (ht : z.Live t)
    {f : (z.hull₂ s p).obj ⟶ₕ (z.hull₂ t p).obj}
    {g : (z.hull s p a).obj ⟶ₕ (z.hull t p b).obj}
    (up : z.Cruise₂ f r) (bot : z.Cruise g r) :
    Mounts f g (z.drain s p q a) (z.drain t p q b) :=
  z.drain_square hp ht hq hb (z.marks_basket hp hs hq ha)
    up.paints (z.plot_drain hp hs hq ha).paints bot
    ((Wind.sends ..).mpr bot.high) (Wind.comm ..)

lemma drain_change (h : z.Visa (p := p) s a b 1) :
    Mounts (Hom.id _) (z.carry s p a b 1) (z.drain s p q a) (z.drain s p q b) :=
  z.drain_mount hp hs hq ha hb hs (z.model_hull₂ hp hs).idPlot
    (z.cruise_one hp hs ha hb h)

lemma drain_ver {A} (ok : z.OK A) (h : z.Visa s a b (z.vertical p A)) :
    Mounts (z.upright₂ s p A) (z.upright s p a b A) (z.drain s p q a) (z.drain s p q b) :=
  z.drain_mount hp hs hq ha hb hs (z.cruise_upright₂ hp hs ok)
    (z.cruise_visa hp hs ha hb h (z.note_nib ..))

omit hb

lemma drain_res (l : t ≤ s) :
    Mounts (z.clipHull₂ s t p) (z.clipHull s t p a)
      (z.drain s p q a) (z.drain t p q a) :=
  z.drain_mount hp hs hq ha ha (hs.mono l) (z.plot_clipHull₂ hp hs l)
    (z.plot_clipHull hp hs ha l)

lemma drain_more {q'} (hq' : z.Seat q') (l : q ≤ q') :
    Mounts (z.upright₂ s p (z.powMat z.q ((q':ℤˢ)-(q:ℤˢ)))) (Hom.id _)
      (z.drain s p q a) (z.drain s p q' a) := by
  obtain ⟨e,k⟩ : ∃ e : ℕˢ, (q':ℤˢ)-(q:ℤˢ) = e := by
    standardize with l; exact ⟨q'-q,by omega⟩
  rw [k]
  have u := z.cruise_upright₂ hp hs (z.ok_powMat z.q e)
  have w : z.winch (p := p) q' = z.jib z.q e * z.winch q := by
    rw [winch,winch,← jib_add,←k,sub_add_cancel]
  rw [nib_pow] at u
  refine z.drain_square hp hs hq' ha (z.marks_basket hp hs hq ha)
    u.paints (z.plot_drain hp hs hq ha).paints (z.model_hull hp hs ha).idPlot ?_ ?_
  · rw [w,Wind.mul]; exact Rod.into ..
  · rw [one_mul,←Wind.pen_mul,w,mul_inv_rev,inv_mul_cancel_right]

omit hp hs hq ha in
lemma paint_proj {U : X.Sub} {K L : z.soil p} (h : Fits (X.quo U) K L) :
    Paints X (X.quo U) U.proj K 1 := by
  intro _ x y hx hy e
  exact h.paints_id (hx := hx) (hy := hy) (by
    rw [Hom.id_apply]; exact (U.proj_view x hx).symm.trans e)

omit ha

lemma drain_launch {x} (hx : z.Strip x) :
    Mounts ((z.upright₂ s p (z.powMat z.q q)).comp (z.launch₂ s p x))
      (z.launch s p x) (z.slice x p) (z.drain s p q .canon) := by
  have m := z.master_marks_film hp hx
  rw [←raise_earth] at m
  have t := (z.cruise_upright₂ hp hs (z.ok_powMat z.q q)).comp (z.plot_launch₂ hp hs hx)
  rw [mul_one,nib_pow,←winch] at t
  have b := z.plot_launch hp hs hx
  refine z.drain_square hp hs hq z.valid_canon m t.paints
    (z.paint_proj b.source) b ?_ ?_
  · exact (Rod.into ..).on (Rod.sends_one.mp b.high)
  · rw [one_mul,←Wind.pen_mul,inv_mul_cancel,Wind.pen_one]

end Boat
end OAI.NumberTheory.RankCircuits.Square
