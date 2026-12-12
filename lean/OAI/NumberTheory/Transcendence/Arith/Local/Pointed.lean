module

public import OAI.NumberTheory.Transcendence.Arith.Local.Place

/-!
# Local Galois data in the global group

Images of local decomposition and inertia groups for a pointed prime,
and a choice of point over each finite place. Also choice of an arithmetic
Frobenius, once shown to exist in another file.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Arith
open Local

variable {p : ℕ} [Fact p.Prime] (K : IntermediateField ℚ ℂ)
variable (ι : qbar →+* Qpbar p)

def decompAt : Subgroup (GK K) := (resK K ι).range

def inertiaAt : Subgroup (GK K) :=
  ((inertia p).subgroupOf (localGal K ι)).map (resK K ι)

theorem inertiaAt_le_decompAt : inertiaAt K ι ≤ decompAt K ι := by
  rintro _ ⟨g,_,rfl⟩
  exact ⟨_,rfl⟩

/-- An arithmetic Frobenius, once existence of Frobenius is proved. -/
def arithFrobAt : GK K :=
  resK K ι ((Classical.epsilon (fun g : localGal K ι =>
    IsGeoFrob (g : GQp p) (resCard K ι)))⁻¹)

theorem arithFrobAt_mem_decompAt : arithFrobAt K ι ∈ decompAt K ι := ⟨_,rfl⟩

theorem decompAt_le_normalizer : decompAt K ι ≤ Subgroup.normalizer (inertiaAt K ι) := by
  rw [inertiaAt]
  refine le_trans ?_ (Subgroup.le_normalizer_map _)
  rw [Subgroup.normalizer_eq_top]
  rintro _ ⟨g,rfl⟩
  exact ⟨_,trivial,rfl⟩

theorem isClosed_decompAt : IsClosed (decompAt K ι : Set (GK K)) :=
  (isCompact_range (continuous_resK K ι)).isClosed

instance : CompactSpace (decompAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_decompAt K ι).isCompact

theorem isClosed_inertiaAt : IsClosed (inertiaAt K ι : Set (GK K)) :=
  (((isClosed_inertia p).preimage continuous_subtype_val).isCompact.image
    (continuous_resK K ι)).isClosed

instance : CompactSpace (inertiaAt K ι) :=
  isCompact_iff_compactSpace.mp (isClosed_inertiaAt K ι).isCompact

variable {K} [NumberField K] (v : FinPlace K)

/-- Fix a point over v. -/
def pointAt : qbar →+* Qpbar v.resPrime := (exists_finPlace K v).choose

@[simp] theorem finPlace_pointAt : finPlace K (pointAt v) = v :=
  (exists_finPlace K v).choose_spec

abbrev decompGroup : Subgroup (GK K) := decompAt K (pointAt v)

abbrev inertiaGroup : Subgroup (GK K) := inertiaAt K (pointAt v)

abbrev arithFrob : GK K := arithFrobAt K (pointAt v)

end Arith

end OAI.NumberTheory.Transcendence
