module

public import OAI.NumberTheory.Transcendence.Groups.RSys.SubGroup

/-!
# Span of orbits

The smallest stable subspace containing a set of vectors. Over a field of
definition, this is again defined. Thus within comparison systems, starting
from rational vectors, the span of orbits by the group is a subobject.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open scoped Pointwise

section

variable {R n : Type*} [CommRing R] [DecidableEq n] [Fintype n]
variable (H : Subgroup (GL n R)) (s : Set (n → R))

/-- Span of the orbits of elements of `s` under `H`. -/
def glOrbitSpan : Submodule R (n → R) :=
  Submodule.span R (SetLike.coe H • s)

lemma glOrbitSpan_le {S : Submodule R (n → R)} :
    glOrbitSpan H s ≤ S ↔ ∀ g ∈ H, ∀ v ∈ s, g.val *ᵥ v ∈ S :=
  Submodule.span_le.trans Set.smul_subset_iff

lemma mulVec_mem_glOrbitSpan {g} (hg : g ∈ H) {v} (hv : v ∈ s) :
    g.val *ᵥ v ∈ glOrbitSpan H s :=
  (glOrbitSpan_le H s).mp le_rfl _ hg _ hv

lemma mem_glOrbitSpan {v} (hv : v ∈ s) : v ∈ glOrbitSpan H s := by
  simpa using mulVec_mem_glOrbitSpan H s H.one_mem hv

lemma matStable_glOrbitSpan {g} (hg : g ∈ H) : MatStable g.val (glOrbitSpan H s) := by
  rw [matStable_iff_le_comap, glOrbitSpan_le]
  intro h hh v hv
  rw [Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec]
  exact mulVec_mem_glOrbitSpan H s (H.mul_mem hg hh) hv

lemma glOrbitSpan_le_iff {S : Submodule R (n → R)} (h : ∀ g ∈ H, MatStable g.val S) :
    glOrbitSpan H s ≤ S ↔ s ⊆ SetLike.coe S :=
  ⟨fun he _ hv => he (mem_glOrbitSpan H s hv), fun he =>
    (glOrbitSpan_le H s).mpr (fun g hg _ hv => h g hg (he hv))⟩

lemma glOrbitSpan_singleton (v) :
    glOrbitSpan H {v} = Submodule.span R (MulAction.orbit H v) := by
  unfold glOrbitSpan
  congr 1
  ext x
  constructor
  · rintro ⟨g, hg, _, rfl, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  · rintro ⟨g, rfl⟩
    exact ⟨g.val, g.prop, v, rfl, rfl⟩

lemma eq_of_mem_glOrbitSpan {N : Type*} [AddCommMonoid N] [Module R N]
    {f g : (n → R) →ₗ[R] N} {x} (hx : x ∈ glOrbitSpan H s)
    (h : ∀ a ∈ H, ∀ v ∈ s, f (a.val *ᵥ v) = g (a.val *ᵥ v)) :
    f x = g x := by
  refine LinearMap.eqOn_span ?_ hx
  rintro _ ⟨a, ha, v, hv, rfl⟩
  exact h a ha v hv

end

variable {n : Type} [DecidableEq n] [Fintype n]
variable {s : Set (n → ℂ)}

lemma DefinedOver.glOrbitSpan {K : Type} [Field K] [Algebra K ℂ]
    {H : Subgroup (GL n ℂ)} (h : DefinedOver K (SetLike.coe H)) (hs : DefinedOver K s) :
    DefinedOver K (SetLike.coe (glOrbitSpan H s)) := by
  apply DefinedOver.sub_span
  rintro σ hσ _ ⟨g, hg, v, hv, rfl⟩
  exact ⟨_, h σ hσ hg, _, hs σ hσ hv, (twist_matrix_mulVec σ g.val v).symm⟩

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*}
variable (X : RSys K I n)

lemma isSub_glOrbitSpan (hs : DefinedOver ℚ s) :
    X.IsSub (glOrbitSpan X.group s) :=
  isSub_iff_group.mpr ⟨X.definedOver_group.glOrbitSpan hs, fun _ => matStable_glOrbitSpan _ _⟩

variable {X} in
lemma IsSub.glOrbitSpan_le_iff {S : Submodule ℂ (n → ℂ)} (h : X.IsSub S) :
    glOrbitSpan X.group s ≤ S ↔ s ⊆ SetLike.coe S :=
  Groups.glOrbitSpan_le_iff _ _ (fun _ => h.stable_group)

lemma dRSub_glOrbitSpan :
    X.dRSub (glOrbitSpan X.group s) = Submodule.span ℂ (X.torsor • s) := by
  rw [dRSub, glOrbitSpan, Submodule.map_span, torsor_eq_image]
  apply congrArg
  ext x
  constructor
  · rintro ⟨_, ⟨g, hg, v, hv, rfl⟩, rfl⟩
    exact ⟨_, ⟨g, hg, rfl⟩, v, hv, mul_smul X.P g v⟩
  · rintro ⟨_, ⟨g, hg, rfl⟩, v, hv, rfl⟩
    exact ⟨_, ⟨g, hg, v, hv, rfl⟩, (mul_smul X.P g v).symm⟩

lemma dRSub_glOrbitSpan_le {S : Submodule ℂ (n → ℂ)} :
    X.dRSub (glOrbitSpan X.group s) ≤ S ↔ ∀ g ∈ X.torsor, ∀ v ∈ s, g.val *ᵥ v ∈ S := by
  rw [dRSub_glOrbitSpan, Submodule.span_le, Set.smul_subset_iff]
  rfl

end RSys

end OAI.NumberTheory.Transcendence.Groups
