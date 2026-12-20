/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module

public import OAI.NumberTheory.RankCircuits.MW.Breeze.Listen
public import OAI.NumberTheory.RankCircuits.MW.Wheel.Sale

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.MW.Breeze
open NSA Growth ScaleSeq HX HX.Obj Square Igneous Freeze

set_option synthInstance.maxSize 4096
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Assembly VF
open scoped Square.CastFees
variable [PlaceAPI] [SQ.Passage]

namespace Hi
variable {z : Archive} (C : Course z)


@[trop_unfold] abbrev film := QS 36000001

theorem marked {F x} (p : z.High.Projects F x)
    {cost} (i : (chart C).Insert amplitude F film cost) :
    C.Marked x cost := by
  obtain ⟨Y,b,u,d,_⟩ := i
  rw [fee] at u
  have f : Y.Fits gS := ⟨_,by trop,b⟩
  refine ⟨Y,_,z.High.projects_project Y f,b,u,?_⟩
  · have a := Hi.d (z.High.projects_project Y f) (project_mark C p)
    rw [Rotor.B] at d
    rtrop


end Hi

open Hi

theorem turntable (z : Archive) : Turntable z where
  rough C x J h a := by
    obtain ⟨F,p,b,e⟩ := h
    apply marked C p
    have i := Palette.insert_rough (cap C) (anchor C p b e a)
      (g:=film) (by trop) (by trop)
    rw [Palette.bill, show (chart C).ρ = 1 from rfl,one_mul] at i
    rw [show Fintype.card (Dot z.E) = z.E.r from Fintype.card_fin _] at i
    exact i
  sharp C Y fit q dia x h n a := by
    obtain ⟨F,p,b,e⟩ := h
    obtain ⟨Z,l,zp⟩ := lit C fit
    apply marked C p
    have t : F.nd (Z q) ≺ 1 := by rtrop [Hi.d p (zp q).1]
    have i := l.insert (fun v => (zp v).2) (g:=film) (by trop) (by trop)
      dia (anchor C p b e a) t
    rw [show (chart C).ρ = 1 from rfl,one_mul] at i
    exact i
