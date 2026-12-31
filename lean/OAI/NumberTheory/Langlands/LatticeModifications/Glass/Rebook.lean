module

public import OAI.NumberTheory.Langlands.LatticeModifications.SupplyBook

/-!
# Reindexing the library along words
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass



set_option autoImplicit false

open scoped Ac

variable {α β : Type} [DecidableEq α] [DecidableEq β] {N : Ac.{0}} [Tensor N]
  (f : Finset α → Finset β)
  (hc : ∀ {a b c}, CatWords a b c → CatWords (f a) (f b) (f c))
  (B : Book N β)

include hc in
lemma cat_empty : f ∅ = ∅ := by
  have h := hc (show CatWords ∅ ∅ ∅ from ⟨by simp, by simp⟩)
  simpa using h.disj

def rebook : Book N α where
  v a := B.v (f a)
  mul a b c := B.mul (f a) (f b) (f c)
  unit := (cat_empty f hc).symm ▸ B.unit

private lemma unit {d a : Finset β} (he : d = ∅) (hb : B.Valid a) :
    let i : Mor (tUnit N) (B.v d) := he.symm ▸ B.unit
    i.IsIso ∧
      i ▷ₐ B.v a ≫ₐ B.mul d a a = (tLUnit _).hom ∧
      B.v a ◁ₐ i ≫ₐ B.mul a d a = (tRUnit _).hom := by
  subst d
  exact ⟨hb.unit_iso, hb.lunit (by simp), hb.runit (by simp)⟩

lemma revalid (hb : ∀ a, B.Valid a) (a) : (rebook f hc B).Valid a where
  assoc h i j k _ := (hb _).assoc (hc h) (hc i) (hc j) (hc k) (Finset.Subset.refl _)
  braid h _ := (hb _).braid (hc h) (Finset.Subset.refl _)
  unit_iso := (unit B (cat_empty f hc) (hb ∅)).1
  lunit _ := (unit B (cat_empty f hc) (hb _)).2.1
  runit _ := (unit B (cat_empty f hc) (hb _)).2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Glass
