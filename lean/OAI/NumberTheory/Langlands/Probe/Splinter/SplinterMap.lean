module

public import OAI.NumberTheory.Langlands.Probe.Splinter.Ascent.SplinterAsc
public import OAI.NumberTheory.Langlands.TriCat.TriAPI

/-!
# Transport of splinters along an exact functor
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe.Splinter

open CategoryTheory Limits TriCat

variable {C D : TriCat.{0}} {F : C ⥤ D} {X : C} {Y : D}

def map (s : Splinter X) (hf : Exact F) (e : F.obj X ≅ Y) : Splinter Y where
  A := F.obj s.A
  B := F.obj s.B
  i := F.map s.i ≫ e.hom
  q := e.inv ≫ F.map s.q
  tri := (hf s.tri).of_iso (.refl _) e (.refl _)

lemma map_mono {s t : Splinter X} (hf : Exact F) (e : F.obj X ≅ Y)
    (h : s ≤ t) : map s hf e ≤ map t hf e := by
  obtain ⟨g, hg⟩ := h
  refine ⟨F.map g, ?_⟩
  change F.map g ≫ F.map t.i ≫ e.hom = F.map s.i ≫ e.hom
  rw [← Category.assoc, ← F.map_comp, hg]

end OAI.NumberTheory.Langlands.Probe.Splinter
