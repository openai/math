module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Projection
import OAI.NumberTheory.Transcendence.MixedTate.DA.Compact
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Peel

/-!
# Geometric inclusion theorem

The finite presentation computes exactly the geometric part of DA.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OAI.NumberTheory.Transcendence.DA

open Cell
open DAgm hiding L

variable {k : Type} [Field k] {A B : Cell (SmFT k)}

lemma inverts (k : Type) [Field k] : (W k).IsInvertedBy (πcell k) :=
  fun _ _ _ h => (refines k).iso h

/-- Geometric inclusion. -/
abbrev inclusion (k : Type) [Field k] : DAgm k ⥤ DA k :=
  DAgm.lift _ (inverts k)

lemma inclusion_map (f : A ⟶ B) : (inclusion k).map ((Q k).map f) = (πcell k).map f :=
  lift_map ..

instance : (inclusion k).IsTriangulated :=
  lift_triangulated exactCell_πcell _

local notation "i" => inclusion k
local notation "q" => Q k
local notation "Y" => cellY (SmFT k)


lemma inclusion_zero (f : (q).obj A ⟶ (q).obj B) (h : (i).map f = 0) : f = 0 := by
  obtain ⟨D,s,g,w,hg⟩ := roof f
  have z : (L k).map ((Y).map g) = (L k).map ((Y).map 0) := by
    rw [(Y).map_zero, (L k).map_zero]
    change (πcell k).map g = 0
    rw [← inclusion_map, ← hg, Functor.map_comp, h, comp_zero]
  obtain ⟨_,t,v,e⟩ := ((refines k).eq_iff (thick_all D) _ _).mp z
  rw [← Functor.map_comp, ← Functor.map_comp, cellY_map_eq_iff] at e
  have := isIso_Q_map w
  rw [← cancel_epi ((q).map s), hg, comp_zero, ← (q).map_zero]
  exact (Q_map_eq_iff ..).mpr ⟨_,t,v,e⟩

instance : (i).Faithful where
  map_injective {X Z} f g h := sub_eq_zero.mp
    (inclusion_zero (A := X.cell) (B := Z.cell) (f - g) (by rw [Functor.map_sub, h, sub_self]))

lemma inclusion_surj (x : (i).obj ((q).obj A) ⟶ (i).obj ((q).obj B)) :
    ∃ f, (i).map f = x := by
  obtain ⟨D,s,u,w,e⟩ := (refines k).roof (thick_all A) (X := (Y).obj B) x
  obtain ⟨g,rfl⟩ := (Y).map_surjective u
  have := isIso_Q_map (f := s) w
  refine ⟨inv ((q).map s) ≫ (q).map g, ?_⟩
  rw [← cancel_epi ((i).map ((q).map s)), ← Functor.map_comp, IsIso.hom_inv_id_assoc,
    inclusion_map, inclusion_map]
  exact e.symm

instance : (i).Full where
  map_surjective {X Z} := inclusion_surj (A := X.cell) (B := Z.cell)

lemma geometric_cell (D : Cell (SmFT k)) : geometric k ((πcell k).obj D) := by
  intro P _ _ h
  induction D using coneInduction with
  | base => exact P.prop_of_isZero ((πcell k).map_isZero (isZero_empty _))
  | attach D hd X n f =>
    exact P.ext_of_isTriangulatedClosed₃ _ (exactCell_πcell f)
      (P.prop_of_iso (((πcell k).commShiftIso n).app (single X)).symm
        (P.le_shift n _ (h X))) hd
  | iso _ _ e h => exact P.prop_of_iso ((πcell k).mapIso e) h

lemma geometric_eq : geometric k = (i).essImage := by
  apply le_antisymm
  · exact fun _ h => h _ (fun X => ⟨(q).obj (single X),⟨Iso.refl _⟩⟩)
  · rintro _ ⟨X,⟨e⟩⟩ P _ _ b
    exact P.prop_of_iso e (geometric_cell X.cell P b)

instance : (geometric k).IsTriangulated := by rw [geometric_eq]; infer_instance

instance : (geometric k).IsClosedUnderIsomorphisms := by rw [geometric_eq]; infer_instance

end OAI.NumberTheory.Transcendence.DA
