module

public import OAI.NumberTheory.Langlands.LatticeModifications.Flight.FundAPI

/-!
Elementary syntax.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Flight PIT _root_.CategoryTheory
open scoped Ac

namespace Hold

variable {ι : Type} {C D : TriCat.{0}} {E L : Ac.{0}}

structure Sun (C D : TriCat.{0}) (ι : Type) (E L : Ac.{0}) where
  F : C ⥤ D
  s : Sky ι D E
  e : AF E L

namespace Sun

variable (r : Sun C D ι E L) {X Y Z : C}

abbrev read (x : C) := r.e (r.s.val 0 (r.F.obj x))
abbrev map (f : X ⟶ Y) : Mor (r.read X) (r.read Y) := r.e.map (r.s.map 0 (r.F.map f))

def into {U V : D} (x) (i : U ≅ V) :
    IsoA (r.s.val x U) (r.s.val x V) :=
  (r.s.test x).iso ⟨D.packMor i.hom, D.packMor i.inv, i.hom_inv_id, i.inv_hom_id⟩

def mapIso (i : X ≅ Y) : IsoA (r.read X) (r.read Y) :=
  r.e.iso (r.into 0 (r.F.mapIso i))

theorem map_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    r.map (f ≫ g) = r.map f ≫ₐ r.map g := by
  unfold map Sky.map
  rw [Functor.map_comp, AF.onTri_comp, AF.map_seq]

theorem map_id (X : C) : r.map (𝟙 X) = aid _ := by
  unfold map
  rw [r.F.map_id]
  have H : r.s.map 0 (𝟙 (r.F.obj X)) = aid _ :=
    (r.s.test 0).map_aid _
  rw [H]
  exact r.e.map_aid _


end Sun

theorem close [Abel E] [Measured E] {F : C ⥤ D} {s : Sky ι D E}
    {X : C} {T : D} {q : F.obj X ⟶ T} {b : ℝ}
    (near : ∀ ε : ℝ, 0 < ε → s.Relates F q (b + ε)) :
    s.Relates F q b := by
  intro ε h
  obtain ⟨Y, r, v, w, a⟩ := near (ε / 2) (half_pos h) _ (half_pos h)
  refine ⟨Y, r, v, w, ?_⟩
  rwa [← add_assoc, add_assoc _ (ε / 2), add_halves] at a

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
