module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder
public import OAI.NumberTheory.Langlands.LatticeModifications.Lumen
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Transporting vouchers and rectangle calculations through a holder

We only need the cuts involved to be salable and wrapped; in the rectangle
calculation, also assume salability of the gear rectangle.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder.Valid

open scoped Ac

variable {B : Bench} {p : Lamp B} {h : Holder p} (v : h.Valid) (l : p.Lit)
variable {X Y E P : B.N}

include v

private theorem one {X} (e : h.c.rank X = 1) : l.palet.rank X = 1 :=
  (v.rank X).symm.trans e

private theorem move_map (f : Mor X Y) {S} (hS : h.sal S) :
    l.palet.map f (h.showCut S) = h.showCut (h.c.map f S) :=
  (v.map f hS).symm

private theorem move_top (f : Mor X Y) :
    l.palet.map f ⊤ = h.showCut (h.c.map f ⊤) :=
  (congrArg (l.palet.map f) (v.top X).symm).trans (v.move_map l f (h.shelf.top X))

private theorem move_wr {X} (Y) {A : h.c.Cut X} (hA : h.sal A) :
    l.palet.wr (h.showCut A) Y = h.showCut (h.c.wr A Y) :=
  (v.wr Y hA).symm

theorem wrapped {A : h.c.Cut X} (hA : h.sal A) (w : h.c.Wrapped A) :
    l.palet.Wrapped (h.showCut A) := by
  obtain ⟨E,P,e,f,hf⟩ := w
  exact ⟨E,P,v.one l e,f,by rw [v.move_top,v.move_wr l E hA,hf]⟩


variable {S : h.c.Cut (Y ⊗ₒ E)} {x y : Spigot Y}

theorem dives (hS : h.sal S) (d : h.c.Dives E S x) :
    l.palet.Dives E (h.showCut S) x := by
  obtain ⟨rx,F,rF,i,di⟩ := d
  refine ⟨v.one l rx, F, v.one l rF, i, ?_⟩
  rw [v.move_top, v.move_wr l F hS]
  have hi := v.sup (h.shelf.map _ (h.shelf.top _)) (h.shelf.wr hS F)
    (A := h.c.map (x.val ≫ₐ Y ◁ₐ i.hom ≫ₐ (tAssoc ..).inv) ⊤)
  rw [sup_eq_right.mpr di] at hi
  exact sup_eq_right.mp hi.symm

theorem checked (c : h.c.Checked E S x) : l.palet.Checked E (h.showCut S) x := by
  obtain ⟨P,f,rfl,w,r,D,e,i,j,hw⟩ := c
  exact ⟨P,f,v.move_top l f,w,⟨r.hot,v.one l r.rank⟩,D,v.one l e,i,j,hw⟩

theorem rated (hS : h.sal S) (r : h.c.Rated E S x) : l.palet.Rated E (h.showCut S) x := by
  refine ⟨v.one l r.1, ?_⟩
  rcases r.2 with c | ⟨F,e,c⟩
  · exact .inl (v.checked l c)
  · refine .inr ⟨F,v.one l e,?_⟩
    erw [Palet.swell,v.move_wr l F hS,v.move_map l _ (h.shelf.wr hS F)]
    exact v.checked l c

variable {l} (lum : Lamp.Lumen l)

include lum


theorem beats (hS : h.sal S) (hx : h.c.Rated E S x) (hy : h.c.Dives E S y) :
    l.palet.Beats x y :=
  lum.beats (v.rated l hS hx) (v.dives l hS hy)

theorem free {A : h.c.Cut X} (hA : h.sal A) (w : h.c.Wrapped A) :
    p.Free (h.showCut A) :=
  lum.free (v.wrapped l hA w)

theorem rectangle {A : h.c.Cut X} {D : h.c.Cut Y}
    (hA : h.sal A) (hD : h.sal D) (wA : h.c.Wrapped A) (wD : h.c.Wrapped D)
    (hr : h.sal (h.g.rect A D)) :
    h.showCut (h.g.rect A D) = p.rectangle (h.showCut A) (h.showCut D) := by
  obtain ⟨E,P,e,f,hf⟩ := wD
  have ep : 0 < l.palet.rank E := by rw [v.one l e]; exact zero_lt_one
  suffices eq : l.palet.map (tAssoc ..).hom (l.palet.wr (h.showCut (h.g.rect A D)) E) =
      l.palet.map (tAssoc ..).hom (l.palet.wr (p.rectangle (h.showCut A) (h.showCut D)) E) by
    apply le_antisymm
    · exact (l.palet.wr_le ep).mp ((l.palet.map_iso_le (tAssoc ..).hom_isIso).mp eq.le)
    · exact (l.palet.wr_le ep).mp ((l.palet.map_iso_le (tAssoc ..).hom_isIso).mp eq.ge)
  have md : l.palet.map f ⊤ = l.palet.wr (h.showCut D) E := by
    rw [v.move_top, v.move_wr l E hD,hf]
  rw [lum.rectangle f (v.wrapped l hA wA) md, v.move_wr l E hr, v.move_wr l P hA,
    v.move_map l _ (h.shelf.wr hr E), v.move_map l _ (h.shelf.wr hA P),
    (h.g.assoc_wr A D E).eq, ← hf]
  apply congrArg
  have hs := h.g.map_rect A ⊤ (aid X) f
  rw [Palet.map_aid] at hs
  exact hs.symm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holder.Valid
