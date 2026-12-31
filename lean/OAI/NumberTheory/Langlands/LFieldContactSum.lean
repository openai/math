module

public import OAI.NumberTheory.Langlands.FinPlace.Place
public import OAI.NumberTheory.Langlands.PlacesContactSum

/-!
# Contact sum on a normal subgroup
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GField

variable {F K : GField} (h : F ≤ K)

lemma res_eq_one (g : K.G) :
    res h g = 1 ↔ ∀ x, g (incl h x) = incl h x := by
  rw [DFunLike.ext_iff]
  exact forall_congr' fun x => by rw [← incl_res, (incl h).injective.eq_iff]; rfl

/-- Relative automorphisms as the restriction kernel. -/
def kerResEquiv :
    letI : Algebra F K := (incl h).toAlgebra
    Gal(K/F) ≃* (res h).ker :=
  letI : Algebra F K := (incl h).toAlgebra
  { toFun := fun g => ⟨g.restrictScalars ℚ, (res_eq_one h _).mpr g.commutes⟩
    invFun := fun g =>
      { g.val with commutes' := (res_eq_one h _).mp g.prop }
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    map_mul' := fun _ _ => rfl }

lemma kerResEquiv_apply :
    letI : Algebra F K := (incl h).toAlgebra
    ∀ g, (kerResEquiv h g).val = g.restrictScalars ℚ :=
  fun _ => rfl

end OAI.NumberTheory.Langlands.GField

namespace OAI.NumberTheory.Langlands.FinPlace

open GField

variable [LocalContactSum] {F K : GField} (v : FinPlace K) (h : F ≤ K)

lemma sum_inertiaNum_ker [Fintype (res h).ker] :
    ∑ g : (res h).ker, v.inertiaNum g.val =
      (absDiffExp v.Comp : ℝ) / v.absRamIdx -
      (absDiffExp (v.below h).Comp : ℝ) / (v.below h).absRamIdx := by
  let : Algebra F K := (incl h).toAlgebra
  have : IsGalois F K := IsGalois.tower_top_of_isGalois ℚ F K
  rw [← (kerResEquiv h).toEquiv.sum_comp]
  exact v.sum_inertiaNum_sub (v.below h) rfl

end OAI.NumberTheory.Langlands.FinPlace
