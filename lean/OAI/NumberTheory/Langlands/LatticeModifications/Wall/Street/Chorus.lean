module

public import OAI.NumberTheory.Langlands.LatticeModifications.Columns.Columns
public import OAI.NumberTheory.Langlands.IsBCExact

/-!
# Spans of columns
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street

variable {A B ι : Type} [CommRing A] [CommRing B] [Fintype ι] [DecidableEq ι]

abbrev chorus (x : Matrix ι ι A) := (Matrix.toLin' x).range

lemma chorus_mul_unit (x : Matrix ι ι A) (y : (Matrix ι ι A)ˣ) :
    chorus (x * y.val) = chorus x := by
  have surj : Function.Surjective (Matrix.toLin' y.val) := (Columns.lin y).surjective
  unfold chorus; rw [Matrix.toLin'_mul]
  exact LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr surj)

lemma chorus_mul (x : (Matrix ι ι A)ˣ) (y : Matrix ι ι A) :
    spanMap (Columns.lin x).toLinearMap (chorus y) = chorus (x.val * y) := by
  unfold chorus
  rw [Matrix.toLin'_mul, LinearMap.range_comp, spanMap_eq_map]
  rfl

omit [DecidableEq ι] in
def broadcast (f : A →+* B) : (ι → A) →ₛₗ[f] (ι → B) :=
  piMapSL fun _ => f.toSemilinearMap

omit [DecidableEq ι] in
lemma broadcast_bc (f : A →+* B) : IsBC (broadcast (ι := ι) f) :=
  .piMap fun _ => .ringHom _

lemma chorus_map (f : A →+* B) (x : Matrix ι ι A) :
    spanMap (broadcast f) (chorus x) = chorus (f.mapMatrix x) := by
  have e (u : ι → A) : broadcast f (Matrix.toLin' x u) =
      Matrix.toLin' (f.mapMatrix x) (broadcast f u) := funext (f.map_mulVec x u)
  refine le_antisymm ?_ ((broadcast_bc f).range_le_spanMap fun u => (e u).symm)
  apply spanMap_le.mpr
  rintro _ ⟨u,rfl⟩
  exact ⟨_,(e u).symm⟩

lemma chorus_unit (x : (Matrix ι ι A)ˣ) :
    chorus x.val = ⊤ :=
  LinearMap.range_eq_top.mpr (Columns.lin x).surjective

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
