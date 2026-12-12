module

public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
public import OAI.NumberTheory.Transcendence.Geo.Point.AffSpace
import OAI.NumberTheory.Transcendence.Geo.Point.FieldRange

/-! # Chart complementary to a coordinate hyperplane -/

@[expose] public section

noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.PSpace

variable {ι κ : Type} [Finite ι] [Finite κ] (S : Scheme.{0})

/-- The coordinate chart open, as an open of the bundled relative space. -/
def relChartOpen (i : ι) : (rel ι S).X.Opens := relChart S i

lemma mem_range_relEmb (e : ι ↪ κ) (x : (rel κ S).X) :
    x ∈ Set.range (relEmb S e).hom ↔ ∀ j ∉ Set.range e, x ∉ relChartOpen S j := by
  let U : Set (rel κ S).X := {y | ∀ j ∉ Set.range e, y ∉ relChartOpen S j}
  suffices h : Set.range (relEmb S e).hom = U by rw [h]; rfl
  apply SFT.range_eq_of_field_pt
  intro K _ s y
  obtain ⟨w, hw⟩ := exists_rep (relPt y)
  rw [relEmb_pt_range e hw]
  have hh (j : κ) : w j = 0 ↔ y.val.support ∉ relChartOpen S j := by
    change _ ↔ ¬ (relPt y).support ∈ chart j
    rw [← inChart_iff, hw.inChart_iff, isUnit_iff_ne_zero, not_not]
  exact ⟨fun h j hj => (hh j).mp (h j hj), fun h j hj => (hh j).mpr (h j hj)⟩

/-- Inclusion of a coordinate chart. -/
def relChartIncl (i : ι) :
    SFT.affSpace {j : ι // j ≠ i} S ⟶ rel ι S :=
  ⟨ofAffine S i, ofAffine_fst S i⟩


instance (i : ι) : IsOpenImmersion (relChartIncl S i).hom := by
  exact (inferInstance : IsOpenImmersion (ofAffine S i))

lemma range_relChartIncl (i : ι) : Set.range (relChartIncl S i).hom = ↑(relChartOpen S i) :=
  congrArg (fun U => U.carrier) (opensRange_ofAffine S i)

lemma rel_hyperplane (i : ι) :
    Set.range (relChartIncl S i).hom =
      (Set.range (relEmb S (.subtype (· ≠ i))).hom)ᶜ := by
  rw [range_relChartIncl]
  ext x
  rw [Set.mem_compl_iff, mem_range_relEmb]
  simp

end AlgebraicGeometry.PSpace
