/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.RadSize
public import OAI.NumberTheory.RankCircuits.Rectangle.ResSlice
public import OAI.NumberTheory.RankCircuits.Lens.Tiles

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.Square
open NSA HX Growth
set_option synthInstance.maxSize 4096


namespace Station
open Params Chassis Sheets Plates Trial Factory

variable (z : Station)

open Classical in
def widen (s t : Slot) : z.X t ⟶ₕ z.X s :=
  if h : z.Live s ∧ t.RadSub s then
    (z.res s t).epiDesc ((z.rad s).slice t.a t.b)
      (z.res_surj h.1 h.2.le) (z.ker_res h.1 h.2.le h.2.t).le
  else 0

@[legal] theorem legal_widen : Legal z.widen := by unfold widen; legal

variable {s t : Slot} (hs : z.Live s) (ht : t.RadSub s)
include hs ht

theorem widen_res :
    (z.widen s t).comp (z.res s t) = (z.rad s).slice t.a t.b := by
  rw [widen, dite_eq_left (And.intro hs ht)]
  ext; simp

private theorem widen_ext {V : z.C.Obj} {f g : z.X t ⟶ₕ V}
    (e : f.comp (z.res s t) = g.comp (z.res s t)) : f = g := by
  ext y
  obtain ⟨x,rfl⟩ := z.res_surj hs ht.le y
  rw [←Hom.comp_apply, e, Hom.comp_apply]

theorem res_widen : (z.res s t).comp (z.widen s t) = Hom.id _ := by
  apply widen_ext z hs ht
  rw [Hom.comp_assoc, z.widen_res hs ht, z.res_slice hs ht.le, Hom.id_comp]

theorem widen_inj : (z.widen s t).Injective := by
  intro i x y e
  have l := congrArg (z.res s t).apply e
  simpa only [←Hom.comp_apply, z.res_widen hs ht, Hom.id_apply] using l

theorem widen_range : (z.widen s t).range = ((z.rad s).slice t.a t.b).range := by
  rw [←z.widen_res hs ht, ←Hom.image_top ((z.widen s t).comp _), Hom.image_comp,
      Hom.image_top, (z.res_surj hs ht.le).range, Hom.image_top]

/-- Naturality with endomorphisms commuting with the radial projections.
Use with vertical, branch, etc. -/
theorem widen_square {f : z.X s ⟶ₕ z.X s} {g : z.X t ⟶ₕ z.X t}
    (rad : ∀ x, f.comp (z.rad s x) = (z.rad s x).comp f)
    (comm : (z.res s t).comp f = g.comp (z.res s t)) :
    (z.widen s t).comp g = f.comp (z.widen s t) := by
  apply widen_ext z hs ht
  rw [Hom.comp_assoc, Hom.comp_assoc f, ←comm, ←Hom.comp_assoc,
      z.widen_res hs ht, RadialView.slice_intertwine rad]

theorem widen_rad (x) :
    (z.widen s t).comp (z.rad t x) = (z.rad s x).comp (z.widen s t) :=
  z.widen_square hs ht ((z.rad_sized hs).comm x) (z.res_rad hs ht.le x)

end Station
end OAI.NumberTheory.RankCircuits.Square
