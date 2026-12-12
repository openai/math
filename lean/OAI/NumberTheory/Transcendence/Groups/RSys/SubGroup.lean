module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Sub
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import OAI.NumberTheory.Transcendence.Groups.Representation.Basic

/-!
# Subobjects and the group

The rational subobjects are exactly the rational subspaces stable by the group.
Here `IsSub` expresses that a subspace (given over ℂ) is a subobject; this includes being
defined over ℚ (`IsSub.defined`).

* `zClosed_glSubStabilizer`.
* `RSys.isSub_iff_group`, `RSys.IsSub.stable_group`, `RSys.IsSub.of_group_le`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

lemma zClosed_vec_subspace {n : Type} [Finite n] (S : Submodule ℂ (n → ℂ)) :
    ZClosed (SetLike.coe S) :=
  regular_id.vPi.zClosed_mem S

lemma zClosed_mat_subspace {n m : Type} [Finite n] [Finite m]
    (S : Submodule ℂ (Matrix m n ℂ)) :
    ZClosed (SetLike.coe S) :=
  regular_id.vMatrix.zClosed_mem S

variable {n : Type} [Fintype n]

lemma zClosed_matStable (S : Submodule ℂ (n → ℂ)) :
    ZClosed {A : Matrix n n ℂ | MatStable A S} := by
  classical
  exact zClosed_mat_subspace (matStabilizer S).toSubmodule

lemma zClosed_glSubStabilizer [DecidableEq n] (S : Submodule ℂ (n → ℂ)) :
    ZClosed (SetLike.coe (glSubStabilizer S)) := by
  have he : SetLike.coe (glSubStabilizer S) = Units.val ⁻¹' {A : Matrix n n ℂ | MatStable A S} :=
    Set.ext (fun _ => mem_glSubStabilizer)
  rw [he]
  exact (zClosed_matStable S).preimage regular_units_val

variable {S : Submodule ℂ (n → ℂ)}

section
variable {K : Type} [Field K] [Algebra K ℂ]

lemma DefinedOver.matStable (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K {A : Matrix n n ℂ | MatStable A S} := by
  intro σ hσ A hA
  have := MatStable.twist hA σ
  rwa [h.twistSub_eq hσ] at this

lemma DefinedOver.glSubStabilizer [DecidableEq n] (h : DefinedOver K (SetLike.coe S)) :
    DefinedOver K (SetLike.coe (Groups.glSubStabilizer S)) :=
  fun _ hσ _ hg =>
    mem_glSubStabilizer.mpr (h.matStable _ hσ (mem_glSubStabilizer.mp hg))

end

namespace RSys

variable [DecidableEq n] {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable {X : RSys K I n}

lemma IsSub.group_le (h : X.IsSub S) : X.group ≤ glSubStabilizer S :=
  X.group_minimal (zClosed_glSubStabilizer S) h.defined.glSubStabilizer
    fun i => mem_glSubStabilizer.mpr (h.stable_gen i)

lemma IsSub.stable_group (h : X.IsSub S) {g : GL n ℂ} (hg : g ∈ X.group) :
    MatStable g.val S :=
  mem_glSubStabilizer.mp (h.group_le hg)

lemma isSub_iff_group :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧
      ∀ g ∈ X.group, MatStable g.val S :=
  ⟨fun h => ⟨h.defined, fun _ hg => h.stable_group hg⟩,
    fun h => isSub_iff_gen.mpr ⟨h.1, fun i => h.2 _ (X.gen_mem_group i)⟩⟩

lemma isSub_iff_group_le :
    X.IsSub S ↔ DefinedOver ℚ (SetLike.coe S) ∧ X.group ≤ glSubStabilizer S :=
  ⟨fun h => ⟨h.defined, h.group_le⟩,
    fun h => isSub_iff_group.mpr ⟨h.1, fun _ hg => mem_glSubStabilizer.mp (h.2 hg)⟩⟩

lemma IsSub.of_group_le {Y : RSys L J n} (h : X.IsSub S)
    (le : Y.group ≤ X.group) : Y.IsSub S :=
  isSub_iff_group_le.mpr ⟨h.defined, le.trans h.group_le⟩

lemma isSub_congr {Y : RSys L J n} (he : X.group = Y.group) :
    X.IsSub S ↔ Y.IsSub S := by
  rw [isSub_iff_group, isSub_iff_group, he]

/-- Any comparison in the torsor transports the same subobject. -/
lemma IsSub.glSub_eq (h : X.IsSub S) {q : GL n ℂ} (hq : q ∈ X.torsor) :
    glSub q S = X.dRSub S := by
  rw [X.torsor_eq_image] at hq
  obtain ⟨g, hg, rfl⟩ := hq
  rw [glSub_mul, (h.stable_group hg).glSub_eq, dRSub_eq_glSub]

end RSys
end OAI.NumberTheory.Transcendence.Groups
