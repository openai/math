module

import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.TensorIsomorphisms

/-!
# Square calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open scoped Ac

variable {C : Ac} {X X' Y Y' Z Z' : C}

/-- A patch from old f to new g, stitched along the verticals i,j. -/
def Patch (i : Mor X X') (j : Mor Y Y') (f : Mor X Y) (g : Mor X' Y') :=
  f ≫ₐ j = i ≫ₐ g

variable {i : Mor X X'} {j : Mor Y Y'} {k : Mor Z Z'}
    {f : Mor X Y} {g : Mor X' Y'}

namespace Patch

lemma flip (h : Patch i j f g) : Patch f g i j := h.symm

lemma seq (h : Patch i j f g) {f' : Mor Y Z} {g' : Mor Y' Z'} (h' : Patch j k f' g') :
    Patch i k (f ≫ₐ f') (g ≫ₐ g') := by
  rw [Patch,Mor.seq_assoc,h',← Mor.seq_assoc,h,Mor.seq_assoc]

lemma down {i' : Mor X' Z} {j' : Mor Y' Z'} {g' : Mor Z Z'} (h : Patch i j f g)
    (h' : Patch i' j' g g') :
    Patch (i ≫ₐ i') (j ≫ₐ j') f g' :=
  (h.flip.seq h'.flip).flip

lemma tensor [SemTensor C] {U V : C} {l : Mor U V} {p : Mor Z U} {q : Mor Z' V}
    (h : Patch i j f g) (h' : Patch k l p q) :
    Patch (i ⊗ₐ k) (j ⊗ₐ l) (f ⊗ₐ p) (g ⊗ₐ q) := by
  rw [Patch, ← tMap_seq, ← tMap_seq,h,h']

lemma map {D : Ac} (h : Patch i j f g) (m : AF C D) :
    Patch (m.map i) (m.map j) (m.map f) (m.map g) := by
  rw [Patch, ← AF.map_seq, ← AF.map_seq,h]

lemma id (i : Mor X X') : Patch i i (aid X) (aid X') := by simp [Patch]

lemma refl (f : Mor X Y) : Patch (aid X) (aid Y) f f := (id f).flip

lemma rev {i : IsoA X X'} {j : IsoA Y Y'} (h : Patch i.hom j.hom f g) :
    Patch i.inv j.inv g f := by
  apply i.hom_isIso.cancel_left.mp
  rw [← Mor.seq_assoc, ← h, Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid,IsoA.hom_inv_seq]

lemma mono {i : IsoA X X'} (h : Patch i.hom j f g) {g'} (h' : Patch i.hom j f g') :
    g = g' := i.hom_isIso.cancel_left.mp (h.symm.trans h')

end Patch

/-- Conjugate by these vertical sides. -/
def stroke (i : IsoA X X') (j : IsoA Y Y') (f : Mor X Y) :=
  i.inv ≫ₐ f ≫ₐ j.hom

lemma stitch (i : IsoA X X') (j : IsoA Y Y') (f : Mor X Y) :
    Patch i.hom j.hom f (stroke i j f) := by
  simp [Patch,stroke]

/-- The far face of a cube. -/
lemma Patch.far {U U' : C} {a : IsoA X Z} {b : Mor X' Z'} {c : Mor Y U} {d : Mor Y' U'}
    {l : Mor U U'} {f' : Mor Z U} {g' : Mor Z' U'}
    (h : Patch i j f g)
    (lft : Patch a.hom b i k) (rgt : Patch c d j l)
    (top : Patch a.hom c f f') (bot : Patch b d g g') :
    Patch k l f' g' :=
  (top.seq rgt).mono (by rw [h]; exact lft.seq bot)

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
