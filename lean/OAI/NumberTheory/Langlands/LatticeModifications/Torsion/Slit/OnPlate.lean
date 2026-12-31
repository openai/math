module

public import OAI.NumberTheory.Langlands.LatticeModifications.Torsion.Slit
public import OAI.NumberTheory.Langlands.Heart
import OAI.NumberTheory.Langlands.SbFactor

/-!
# Skin in a heart
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Torsion

open CategoryTheory
open scoped Ac


namespace Slit

variable {C : TriCat.{0}} {X Y : C} {f g : X ⟶ X} {f' g' : Y ⟶ Y}

def post (s : Slit C f g) {D : TriCat.{0}} {F : C ⥤ D} (e : TriCat.Exact F) :
    Slit D (F.map f) (F.map g) where
  T := F.obj s.T
  S := F.obj s.S
  inc := F.map s.inc
  proj := F.map s.proj
  other := F.map s.other
  onto := F.map s.onto
  tri := e s.tri
  other_tri := e s.other_tri
  factor := by rw [← F.map_comp, s.factor]
  reverse := by rw [← F.map_comp, s.reverse]

def dress (s : Slit C f g) (i : Y ≅ X) (u : f' ≫ i.hom = i.hom ≫ f)
    (v : g' ≫ i.hom = i.hom ≫ g) :
    Slit C f' g' where
  T := s.T
  S := s.S
  inc := s.inc ≫ i.inv
  proj := i.hom ≫ s.proj
  other := s.other ≫ i.inv
  onto := i.hom ≫ s.onto
  tri := s.tri.of_iso (.refl _) i.symm (.refl _) (by simp) (by simp)
  other_tri := s.other_tri.of_iso (.refl _) i.symm (.refl _) (by simp) (by simp)
  factor := by
    rw [← cancel_mono i.hom, u, Category.assoc, Category.assoc,
        Category.assoc, i.inv_hom_id, Category.comp_id, s.factor]
  reverse := by
    rw [← cancel_mono i.hom, v, Category.assoc, Category.assoc,
        Category.assoc, i.inv_hom_id, Category.comp_id, s.reverse]

variable {P : Cuts C} {p : ℝ} {Z : P.heart p} {a b : Mor Z Z}

private theorem piece (h : ExactA a b) :
    C.tri a.range.incl.unheart b.factor.unheart := by
  apply Cuts.shortExact_iff.mp
  refine ⟨a.range.incl_monic, ?_, b.factor_epic⟩
  rw [← ExactA.epi_seq a.factor_epic, ← ExactA.seq_mono b.range.incl_monic,
      a.factor_incl, b.factor_incl]
  exact h

theorem in_heart (h : ExactA a b) (k : ExactA b a) :
    Nonempty (Slit C a.unheart b.unheart) :=
  ⟨{ T := a.range.obj.val
     S := b.range.obj.val
     inc := a.range.incl.unheart
     proj := b.factor.unheart
     other := b.range.incl.unheart
     onto := a.factor.unheart
     tri := piece h
     other_tri := piece k
     factor := congrArg Mor.unheart a.factor_incl
     reverse := congrArg Mor.unheart b.factor_incl }⟩

end Slit
end Torsion
end OAI.NumberTheory.Langlands.LatticeModifications
