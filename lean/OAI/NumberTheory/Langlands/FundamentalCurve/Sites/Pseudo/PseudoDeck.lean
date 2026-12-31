module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.Deck
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Deck.DeckMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.Total
public import Mathlib.CategoryTheory.Endomorphism

/-!
# Discrete quotient for a pseudofunctor
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Opposite TopologicalSpace

variable {k : Type} [CommRing k] {D E : Display k} {X Y Z : D.Test}

namespace Pseudo

variable {C : Type} [SmallCategory C] (P : Pseudo k C)
variable {G : Type} [Group G] {c : C} (φ : G →* End c)

/-- Arrow in a pseudofunctor quotient. -/
@[ext]
structure DeckArr (X Y : (P.obj c).Test) where
  tag : G
  total : (P.incl c).obj X ⟶ (P.incl c).obj Y
  idx : total.idx = φ tag

variable {P} {A : (P.obj c).Test}

/-- The inverse arrow to a shift has inverse index. -/
private theorem mkInv (g : G) :
    ∃ b : DeckArr P φ ((P.map (φ g)).obj A) A,
      b.tag = g⁻¹ ∧ P.shift (φ g) A ≫ b.total = 𝟙 _ ∧
        b.total ≫ P.shift (φ g) A = 𝟙 _ := by
  have r : (φ g : c ⟶ c) ≫ φ g⁻¹ = 𝟙 _ := by
    change φ g⁻¹ * φ g = 1
    rw [← map_mul, inv_mul_cancel, map_one]
  have l : (φ g⁻¹ : c ⟶ c) ≫ φ g = 𝟙 _ := by
    change φ g * φ g⁻¹ = 1
    rw [← map_mul, mul_inv_cancel, map_one]

  have : IsIso (φ g : c ⟶ c) := ⟨⟨_,r,l⟩⟩
  refine ⟨⟨g⁻¹, inv (P.shift (φ g) A), ?_⟩, rfl, IsIso.hom_inv_id _, IsIso.inv_hom_id _⟩
  have e := congrArg TotalArr.idx (IsIso.hom_inv_id (P.shift (φ g) A))
  rw [comp_idx, shift_idx, id_idx] at e
  exact (cancel_epi (φ g : c ⟶ c)).mp (e.trans r.symm)

variable (P)

/-- Deck action from a pseudofunctor. -/
def deck : Deck (P.obj c) G where
  Arr := DeckArr P φ
  unit f := ⟨1, (P.incl c).map f, by rw [incl_map_idx, map_one]; rfl⟩
  comp f g :=
    ⟨g.tag * f.tag, f.total ≫ g.total, by rw [comp_idx, f.idx, g.idx, map_mul]; rfl⟩
  id_comp f := DeckArr.ext (mul_one _) (by simp)
  comp_id f := DeckArr.ext (one_mul _) (by simp)
  assoc f g h := DeckArr.ext (mul_assoc _ _ _).symm (Category.assoc ..)
  unit_comp f g := DeckArr.ext (one_mul _).symm ((P.incl c).map_comp _ _)
  proj f := baseMap (X := (P.incl c).obj _) (Y := (P.incl c).obj _) f.total
  proj_unit f := (P.incl c).base_map f
  proj_comp f g := baseMap_comp ..
  tag' f := f.tag
  tag_unit' _ := rfl
  tag_comp' _ _ := rfl
  injective h := (incl_map_inj ..).mp (congrArg DeckArr.total h)

  lift f h := by
    obtain ⟨g,e⟩ := exists_incl_map f.total (by rw [f.idx, h, map_one]; rfl)
    exact ⟨g, DeckArr.ext h.symm e.symm⟩
  move g := P.map (φ g)
  shift' g X := ⟨g, P.shift (φ g) X, rfl⟩
  iso' g X := by
    obtain ⟨b, hb, hb₁, hb₂⟩ := mkInv (A := X) φ g
    refine ⟨b, DeckArr.ext ?_ ?_, DeckArr.ext ?_ ?_⟩
    · simp [hb]
    · exact hb₁.trans ((P.incl c).map_id _).symm
    · simp [hb]
    · exact hb₂.trans ((P.incl c).map_id _).symm
  tag_shift' _ _ := rfl
  proj_shift _ _ := shift_base ..
  natural' g _ _ f := DeckArr.ext ((mul_one g).trans (one_mul _).symm) (shift_nat _ f)


/-- Inclusion in the total display. -/
def deckIncl : DisplayMap (P.deck φ).quot P.total where
  data X := ((P.incl c).obj ((P.deck φ).up X)).data
  map' f := DeckArr.total f
  map_id' _ := (P.incl c).map_id _
  map_comp' _ _ := rfl
  base_map' _ := rfl

instance : IsSiteMap (P.deckIncl φ) :=
  Deck.isSiteMap _ _ (fun f _ h => (cartesian_incl_map_iff f).mpr h)

end Pseudo

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
