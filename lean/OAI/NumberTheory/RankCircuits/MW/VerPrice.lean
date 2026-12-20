/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.SQ.Bill

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW

open NSA Growth HX HX.Obj Square Square.Curve
open scoped Square.CastFees

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.unusedSectionVars false

variable {z : Station} (k : SQ.Setup z)

/-- Row price times ν bounds pole cost within a slot. -/
theorem ver_price {s : Slot} {x M} (hs : s.Mod z.u) (hx : z.u.Mod x)
    (ready : k.Ready M) {A} (hp : z.u.Mod (z.price A)) :
    (k.slot s x M).Budget z.u (k.slot s x M) (z.ver s A) (z.price A * s.nu) := by
  have live : z.Live s := by trop
  obtain ⟨b,n,w,u,b₁,b₂⟩ := z.clear A
  have ok := z.ok_scalar w
  rw [← z.ht_scalar_eq] at b₁
  have c : z.Cheap (z.scalar b) := by trop only [hp,b₁,z.price_le ok]
  have a : z.Cheap A := by trop only [hp]
  let i : (z.X s).Aut := ⟨_,z.ver_scalar_bijective live c n⟩
  have y : z.u.Mod (x + z.price A) := by trop only [hx,hp]
  have bound {P} (h : z.OK P) (p : z.ht P ≤ z.price A + 1/z.n) :=
    k.slot_ver hs hx y ready ready h (by trop only [p]) (fun _ _ => h.flies ..)
  have inv := (bound ok b₁).inverse i.symm
    (show i.hom.comp i.symm.hom = _ by ext; simp)
    (show i.symm.hom.comp i.hom = _ by ext; simp)
  rw [show z.ver s A = i.symm.hom.comp (z.ver s (b • A)) by
    rw [z.ver_smul live c a]
    change _ = i.symm.hom.comp (i.hom.comp _); ext; simp]
  refine (inv.comp (bound u b₂)).relax ?_
  have v := (k.slot_price_width hs y hx ready).change ⊤
  rw [add_sub_cancel_left,max_eq_right (by trop only)] at v
  rw [Bundle.d_top, Bundle.d_top] at v
  trop -triggers only [v]

end OAI.NumberTheory.RankCircuits.MW
