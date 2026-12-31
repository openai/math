module

public import Mathlib.RingTheory.Localization.Basic
public import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Maps from a localization to a non-commutative algebra
-/

public section

namespace OAI.RingTheory.Langlands.LocalizationNC

variable {k R S L : Type*} [CommSemiring k]
  [CommSemiring R] [CommSemiring S] [Semiring L]
  [Algebra k R] [Algebra k S] [Algebra R S] [IsScalarTower k R S] [Algebra k L]

theorem centralizer_isUnit {X : Set L} (x : Subalgebra.centralizer k X)
    (h : IsUnit (x : L)) : IsUnit x := by
  let y : Subalgebra.centralizer k X :=
    ⟨↑h.unit⁻¹, fun z hz ↦ Commute.units_inv_right (x.2 z hz)⟩
  exact ⟨⟨x, y, Subtype.ext (Units.mul_inv h.unit),
    Subtype.ext (Units.inv_mul h.unit)⟩, rfl⟩

variable {M : Submonoid R} [IsLocalization M S] {f : R →ₐ[k] L} (hf : ∀ y : M, IsUnit (f y))

variable (M) in
omit [Algebra k R] [IsScalarTower k R S] in
include M in
theorem ext_iff {g₁ g₂ : S →ₐ[k] L} :
    g₁ = g₂ ↔ ∀ x, g₁ (algebraMap R S x) = g₂ (algebraMap R S x) := by
  constructor
  · rintro rfl _; rfl
  intro h
  refine AlgHom.ext fun z ↦ ?_
  obtain ⟨⟨x,y⟩, hz⟩ := IsLocalization.surj M z
  apply ((IsLocalization.map_units S y).map g₁).mul_right_cancel
  rw [← map_mul, hz, h, h, ← map_mul, hz]

variable (S)
include hf

theorem exists_lift : ∃ g : S →ₐ[k] L, ∀ x, g (algebraMap R S x) = f x := by
  let X := Set.range f
  let A := Subalgebra.centralizer k (Set.centralizer X)
  have hcomm : ∀ a ∈ X, ∀ b ∈ X, a * b = b * a := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    rw [← map_mul, mul_comm, map_mul]
  let : CommSemiring A := { (inferInstance : Semiring A) with
    mul_comm a b := Subtype.ext (Set.centralizer_centralizer_comm_of_comm (.of_forall₂ hcomm) _ a.2 _ b.2) }
  let f' := f.codRestrict A fun x ↦ Set.subset_centralizer_centralizer (Set.mem_range_self x)
  have hf' (y : M) : IsUnit (f' y) := centralizer_isUnit _ (hf y)
  refine ⟨A.val.comp (IsLocalization.liftAlgHom hf'), fun x ↦ ?_⟩
  exact congrArg Subtype.val
    (IsLocalization.lift_eq (g := f'.toRingHom) (S := S) hf' x)

/-- The induced map on the localization. -/
noncomputable def liftAlgHom : S →ₐ[k] L :=
  (exists_lift S hf).choose

@[simp]
theorem lift_algebraMap (x : R) : liftAlgHom S hf (algebraMap R S x) = f x :=
  (exists_lift S hf).choose_spec x

end OAI.RingTheory.Langlands.LocalizationNC
