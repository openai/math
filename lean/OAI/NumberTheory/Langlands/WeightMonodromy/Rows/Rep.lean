module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Realization

/-!
# The translation representation on rows

This is the representation `L(c)`: every summand of `c` occurs
with multiplicity its dimension. In particular the row space has dimension the sum of
squared dimensions, and the minimal polynomial and all polynomial ranks can be read off.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Rows

open Module

variable {G K : Type} [Group G] [TopologicalSpace G] [NormedField K]
variable (R : Rows G K)

/-- Translation representation on rows. -/
abbrev rep := FRep.of R.act

/-- Any linear map realizing the row as the matrix intertwines translation. -/
theorem map_act (X : FRep K G) (f : (R.ι → K) →ₗ[K] End K X)
    (hf : ∀ g, f (R.row g) = X.ρ g) (g : G) (x : R.ι → K) :
    f (R.act g x) = X.ρ g * f x := by
  have : f.comp (R.act g) = (LinearMap.mulLeft K (X.ρ g)).comp f :=
    R.row_ext fun h ↦ by
      change f (R.act g (R.row h)) = X.ρ g * f (R.row h)
      rw [R.act_row, hf, hf, map_mul]
  exact LinearMap.congr_fun this x

theorem map_right (X : FRep K G) (f : (R.ι → K) →ₗ[K] End K X)
    (hf : ∀ g, f (R.row g) = X.ρ g) (g : G) (x : R.ι → K) :
    f (R.right g x) = f x * X.ρ g := by
  have : f.comp (R.right g) = (LinearMap.mulRight K (X.ρ g)).comp f :=
    R.row_ext fun h ↦ by
      change f (R.right g (R.row h)) = f (R.row h) * X.ρ g
      rw [R.right_row, hf, hf, map_mul]
  exact LinearMap.congr_fun this x

namespace Realization

variable {R} {I : Type} {X : I → FRep K G} (t : R.Realization X)

theorem equiv_act (g : G) (x : R.ι → K) (i : I) :
    t.equiv (R.act g x) i = (X i).ρ g * t.equiv x i :=
  R.map_act _ ((LinearMap.proj i).comp t.equiv.toLinearMap) (fun h ↦ t.equiv_row h i) g x

theorem equiv_right (g : G) (x : R.ι → K) (i : I) :
    t.equiv (R.right g x) i = t.equiv x i * (X i).ρ g :=
  R.map_right _ ((LinearMap.proj i).comp t.equiv.toLinearMap) (fun h ↦ t.equiv_row h i) g x

include t in
theorem iso_rep [Finite I] : R.rep.Iso (FRep.pi fun i ↦ (X i).copies (X i).dim) := by
  let e (i : I) : End K (X i) ≃ₗ[K] (X i).copies (X i).dim :=
    ((finBasis K (X i)).constr K).symm
  refine ⟨{ toLinearEquiv := t.equiv.trans (.piCongrRight e), isIntertwining' := ?_ }⟩
  intro g
  refine LinearMap.ext fun x ↦ ?_
  funext i j
  exact LinearMap.congr_fun (t.equiv_act g x i) _

include t in
theorem act_eq_one_iff (g : G) : R.act g = 1 ↔ ∀ i, (X i).ρ g = 1 := by
  constructor
  · intro h i
    rw [← t.equiv_row]
    have : R.row g = R.row 1 := by
      simpa only [h, End.one_apply, mul_one] using (R.act_row g 1).symm
    rw [this, t.equiv_row, map_one]
  · intro h
    refine LinearMap.ext fun x ↦ t.equiv.injective (funext fun i ↦ ?_)
    rw [End.one_apply, t.equiv_act, h, one_mul]

end Realization

end OAI.NumberTheory.Langlands.WeightMonodromy.Rows
