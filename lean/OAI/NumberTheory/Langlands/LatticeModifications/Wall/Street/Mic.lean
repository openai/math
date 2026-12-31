module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Clip.Net.Etale

/-!
# Tapping perfect points on charted spaces
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

open AG Space _root_.CategoryTheory Clip

variable {k : Type} [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
    {X Y : Space k} [ChartedAPI k]

lemma mic [FpqcSheaf Y] (hx : Charted X)
    (f : ∀ {A : CommAlgCat.{0} k} [PerfectRing A p], X A → Y A)
    (nat : ∀ {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p]
      (g : A ⟶ B) (x : X A), f (X.map g x) = Y.map g (f x)) :
    ∃ m : X ⟶ Y, ∀ {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A), m.app x = f x := by
  obtain ⟨m,h⟩ := (Net.crystal_thick p hx).desc (𝟙 X)
    (fun _ a => Y.map a.into (@f _ a.good a.point))
    (fun g _ a => (Y.map_comp a.into g _).symm) (by
      rintro _ _ a b ⟨g,e,t⟩
      have : PerfectRing a.ring p := a.good
      have : PerfectRing b.ring p := b.good
      erw [←t, Y.map_comp, ←nat, e])
  exact ⟨m, fun x =>
    (h x ((Net.crystal p X).itself (show PerfectRing _ p by infer_instance))).trans
      (Y.map_id _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
