module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Sleeve
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts

/-!
# Display at a lamp
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open PIT Mirror
open scoped Ac

namespace Window
variable {B : Bench} {p : Lamp B} {h : Holder p}
  (v : h.Valid) (l : p.Lit) {X Y E : B.N}
  {S : h.c.Cut (Y ⊗ₒ E)} {x : Spigot Y}

include v

lemma rank : h.c.rank = l.palet.rank := funext v.rank

lemma map (f : Mor X Y) {A} (ha : h.sal A) :
    h.showCut (h.c.map f A) = l.palet.map f (h.showCut A) :=
  v.map f ha

lemma column (f : Mor X Y) :
    h.showCut (h.c.map f ⊤) = l.palet.map f ⊤ := by
  rw [map v l _ (h.shelf.top _), v.top]
  rfl

lemma wr {A : h.c.Cut X} (ha : h.sal A) (D : B.N) :
    h.showCut (h.c.wr A D) = l.palet.wr (h.showCut A) D :=
  v.wr D ha

lemma mono {A C : h.c.Cut X} (ha : h.sal A) (hc : h.sal C) (le : A ≤ C) :
    h.showCut A ≤ h.showCut C :=
  inf_eq_left.mp ((v.inf ha hc).symm.trans (by rw [inf_eq_left.mpr le]))

lemma dives (hs : h.sal S) (d : h.c.Dives E S x) : l.palet.Dives E (h.showCut S) x where
  rank := by rw [← rank v l, d.rank]
  witness := by
    obtain ⟨D, hd, e, k⟩ := d.witness
    refine ⟨D, by rw [← rank v l, hd], e, ?_⟩
    rw [← column v, ← wr v l hs]
    exact mono v (h.shelf.map _ (h.shelf.top _)) (h.shelf.wr hs _) k

lemma checked (r : h.c.Checked E S x) : l.palet.Checked E (h.showCut S) x := by
  obtain ⟨P, a, rfl, d⟩ := r
  refine ⟨P, a, (column v l a).symm, ?_⟩
  unfold Palet.Reads
  rw [← rank v l]
  exact d

lemma rated (hs : h.sal S) (r : h.c.Rated E S x) : l.palet.Rated E (h.showCut S) x := by
  refine ⟨by rw [← rank v l, r.1], ?_⟩
  rcases r.2 with d | ⟨F, hf, d⟩
  · exact Or.inl (checked v l d)
  refine Or.inr ⟨F, by rw [← rank v l, hf], ?_⟩
  have k := checked v l d
  unfold Palet.swell at k ⊢
  rw [map v l _ (h.shelf.wr hs _), wr v l hs] at k
  exact k

lemma wrapped {A : h.c.Cut X} (ha : h.sal A) (k : h.c.Wrapped A) :
    l.palet.Wrapped (h.showCut A) := by
  obtain ⟨D,P,hd,f,eq⟩ := k
  exact ⟨D,P,by rw [← rank v l, hd],f,by rw [← column v, eq, wr v l ha]⟩


lemma rectangle (lum : Lamp.Lumen l) {A : h.c.Cut X} {C : h.c.Cut Y}
    (ha : h.sal A) (hc : h.sal C) (hs : h.sal (h.g.rect A C))
    (wa : h.c.Wrapped A) (wc : h.c.Wrapped C) :
    h.showCut (h.g.rect A C) = p.rectangle (h.showCut A) (h.showCut C) := by
  obtain ⟨F,P,hf,f,eq⟩ := wc
  have covered : l.palet.map f ⊤ = l.palet.wr (h.showCut C) F := by
    rw [← column v, eq, wr v l hc]
  have canon : h.c.map (tAssoc X Y F).hom (h.c.wr (h.g.rect A C) F) =
      h.c.map (X ◁ₐ f) (h.c.wr A P) := by
    refine (h.g.assoc_wr A C F).eq.trans ?_
    rw [← eq]
    exact ((h.g.map_rect A ⊤ (aid X) f).trans (by rw [Palet.map_aid])).symm
  apply congrArg h.showCut at canon
  rw [map v l _ (h.shelf.wr hs _), map v l _ (h.shelf.wr ha _),
    wr v l hs, wr v l ha, ← lum.rectangle f (wrapped v l ha wa) covered] at canon
  apply congrArg (l.palet.map (tAssoc X Y F).inv) at canon
  rw [Palet.map_hom_inv, Palet.map_hom_inv] at canon
  have pos : 0 < l.palet.rank F := by rw [← rank v l, hf]; exact zero_lt_one
  exact le_antisymm ((l.palet.wr_le pos).mp canon.le) ((l.palet.wr_le pos).mp canon.ge)


lemma sleeve (lum : Lamp.Lumen l) (stock : Stock (g := h.gear) h.shelf)
    (alpha : h.alpha h.width = p.τ) (closed : ClosedRect h) : Sleeve h where
  valid := v
  stock := stock
  alpha := alpha
  closed := closed
  rectangle ha hc := rectangle v l lum ha hc (closed ha hc)
    (Shop.wrapped stock.ready ha) (Shop.wrapped stock.ready hc)
  beats := by
    intro _ _ _ _ cmd
    obtain ⟨_, _, t, d⟩ := cmd
    exact lum.beats (rated v l t.sal t.rated) (dives v l t.sal d)
  free ha := lum.free (wrapped v l ha (Shop.wrapped stock.ready ha))

end Window

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
