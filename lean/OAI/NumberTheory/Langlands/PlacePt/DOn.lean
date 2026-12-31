module

public import OAI.NumberTheory.Langlands.MotionPeriod

/-! Stabilizer images at lower levels. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]

open Set
namespace PlacePt

variable (x : PlacePt K)

variable {G : Type} [Group G] [TopologicalSpace G] [T2Space G] (q : K →ₜ* G)

/-- Image of the stabilizer at level `q`. -/
def DOn : ClosedSubgroup (TimeGroup G) where
  toSubgroup := x.D.toSubgroup.map (TimeGroup.map q)
  isClosed' := by
    have hp : IsProperMap (TimeGroup.map q) :=
      isProperMap_id.prodMap q.continuous.isProperMap
    exact hp.isClosedMap _ x.D.isClosed'

lemma coe_DOn : (x.DOn q : Set _) = TimeGroup.map q '' x.D := rfl

/-- Canonical projection on the stabilizer level. -/
def toDOn : x.D →ₜ* x.DOn q where
  toFun z := ⟨_, show TimeGroup.map q z ∈ _ from ⟨z,z.2,rfl⟩⟩
  continuous_toFun := ((TimeGroup.map q).continuous.comp continuous_subtype_val).subtype_mk _
  map_one' := Subtype.ext (map_one (TimeGroup.map q))
  map_mul' _ _ := Subtype.ext (map_mul (TimeGroup.map q) _ _)

lemma coe_toDOn (z : x.D) : (x.toDOn q z : TimeGroup G) = TimeGroup.map q z := rfl

lemma surjective_toDOn : Function.Surjective (x.toDOn q) := by
  rintro ⟨_,z,hz,rfl⟩
  exact ⟨⟨z,hz⟩,rfl⟩

lemma hasPeriod_DOn : TimeGroup.HasPeriod (x.DOn q) x.rational.period where
  nonneg := Place.period_nonneg _
  range_tau := by
    rw [← x.hasPeriod.range_tau]
    change _ = range (TimeGroup.tau _ ∘ x.toDOn q)
    rw [range_comp, (x.surjective_toDOn q).range_eq, image_univ]

variable {H : Type} [Group H] [TopologicalSpace H] [T2Space H] (r : G →ₜ* H)

lemma coe_DOn_comp :
    (x.DOn (r.comp q) : Set _) = TimeGroup.map r '' (x.DOn q) := by
  rw [coe_DOn, coe_DOn, image_image]
  rfl

lemma DOn_id : x.DOn (ContinuousMonoidHom.id K) = x.D :=
  SetLike.coe_injective (image_id _)

end PlacePt

end OAI.NumberTheory.Langlands
