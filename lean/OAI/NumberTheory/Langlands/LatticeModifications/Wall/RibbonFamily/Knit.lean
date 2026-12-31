module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.UniformSourceAPI.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Outlines
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Source
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Tax.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.RibbonFamily.Spray

/-!
Rate from the four family seams.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Filter AG Space

variable {R : Roster} {S : Shape R}

namespace RibbonFamily

open Watermark

variable [ScreenAPI R] [AxleLaw S] [AnchorAPI R.k] [PlateauAPI R]
    [ArmAPI R] [HeightIdealAPI R.k] [BuildAPI R]

lemma uniform (diag : Borders S) (tax : Taxes S) (pay : Paints S) (margin : Margin S)
    (sp : Springboard S) (tall : Tall S) (re : Store.Reusable S)
    (B : Ordnance S) (hB : B.Tuned) : ∃ w : Rate S, ∀ x y, w.val x = w.val y := by
  obtain ⟨_,_,_,on⟩ := lights B hB
  obtain ⟨m,hm⟩ := Shape.eventually_ordHigh.mp (ArmAPI.armed S)
  obtain ⟨l,l₁,lm,t,d,i,p,f⟩ := ((eventually_ge_atTop 1).and
    ((eventually_ge_atTop m).and (tall.and (diag.and (tax.and (pay.and margin)))))).exists
  obtain ⟨Z,z⟩ := d
  obtain ⟨I,h⟩ := i Z z
  obtain ⟨c,hc,paid⟩ := p Z z I h
  obtain ⟨r,hr,cheap⟩ := f Z z I h
  refine ⟨⟨fun _ => r*c, fun _ => mul_pos hr hc, ?_⟩, fun _ _ => rfl⟩
  intro A ha b
  obtain ⟨M,n,w,d,cap,y⟩ := h.build (b.low l) (sp B.D l).1 on.nonzero on.small
  exact spray sp re ⟨l,M,d⟩ b hr (t.settled b)
    ⟨l₁,n,w,cheap b M n d cap y⟩ cap (h.support z b) (paid b) ha (hm _ lm)

theorem assemble [PlumbAxleLaw S] [S.CanopyAPI] [Axle.ShadeLaw S]
    (diag : Borders S) (tax : Taxes S) (pay : Paints S) (margin : Margin S)
    (k : Keys S) (sp : Springboard S) (tall : Tall S)
    (leaf : ∀ᶠ l in atTop, ∀ b : Badge S R.home, b.Leafy l)
    (re : Store.Reusable S) : UniformSourceAPI S where
  supply := by
    rintro ⟨B,hB⟩
    obtain ⟨w,c⟩ := uniform diag tax pay margin sp tall re B hB
    obtain ⟨W,v,use⟩ := supplies k sp tall leaf re w B hB
    exact ⟨w.aperture,W,c,v,use⟩

end RibbonFamily

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
