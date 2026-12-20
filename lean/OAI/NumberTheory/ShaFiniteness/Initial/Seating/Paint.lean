module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Palette
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Paints

/-!
# Painted mask as palette projection
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
set_option synthInstance.maxSize 4096

namespace Boat
open Params

variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
  {I : Type} (c : Palette z.H I) (s : Set I) (r : z.Pen p)

/-- Germ pruning picks a palette component. -/
def Picking : Prop :=
  ∀ {o} {U : z.H.Zone z.w} {x : z.Bit o},
    U ≤ z.master p → x ∈ₕ U → ∃ y ∈ₕ c.pick s U,
      x - y ∈ₕ c.pick sᶜ U ∧ Tint z.sea (r.paint (z.dyeHot p x)) (z.dyeHot p y)

variable {z c s r}
lemma Picking.paints {X : z.Stage} {K L : z.soil p} {f : X.obj ⟶ₕ X.obj}
    (h : z.Picking c s r) (g : Paints X X f K r) (t : Fits X K L) :
    c.proj s X.obj = f := by
  ext u
  obtain ⟨x,hx,rfl⟩ := X.rep u
  obtain ⟨y,hy,hxy,e⟩ := h t.master hx
  have ky := c.pick_le s X.num hy
  rw [(g.iff t _ ky).mpr (e.mono t.low),c.proj_eq]
  unfold Stage.view
  rw [sub_view,Sub.view_mem,Sub.view_mem,Palette.part_zone,Palette.part_zone]
  exact ⟨(le_sup_left : c.pick s X.num ≤ _) hy,(le_sup_left : c.pick sᶜ X.num ≤ _) hxy⟩

end Boat
end OAI.NumberTheory.RankCircuits.Square
