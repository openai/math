module

public import OAI.NumberTheory.Langlands.HTensor
import OAI.Analysis.Langlands.SemilinearGramIsometry

/-!
# Isometries of Hilbert tensor products

* `HTensor.liftIso`, `HTensor.liftIsoStar`: extension by checking a Gram identity.
* `comm`, `lid`, `rid`.
-/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.HTensor

open Analysis.Langlands

open scoped ComplexConjugate

variable {𝕜 E F G : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G]

variable (𝕜 E F) in
lemma dense_span_tmul :
    Dense (Submodule.span 𝕜 (Set.range (fun x : E × F => x.1 ⊗₂ₜ[𝕜] x.2)) :
      Set (E ⊗₂[𝕜] F)) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, eq_top_iff]
  intro t ht
  clear ht
  refine HTensor.induction_on t ?_ ?_ ?_
  · exact Submodule.isClosed_topologicalClosure _
  · intro x y
    exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(x, y), rfl⟩)
  · exact fun _ _ hs ht => add_mem hs ht

section

variable [CompleteSpace G]
variable (f : E → F → G)

section
variable (hf : ∀ x x' y y', inner 𝕜 (f x y) (f x' y') =
  inner 𝕜 x x' * inner 𝕜 y y')
include hf

private lemma exists_liftIso :
    ∃ g : E ⊗₂[𝕜] F →ₗᵢ[𝕜] G, ∀ x y, g (x ⊗₂ₜ[𝕜] y) = f x y := by
  obtain ⟨g, hg⟩ := exists_semilinear_isometry_of_gram (RingHom.id 𝕜) (fun _ => rfl)
    (dense_span_tmul 𝕜 E F) (y := fun z => f z.1 z.2)
    (fun i j => by simp [hf])
  exact ⟨g, fun x y => hg (x, y)⟩

/-- Isometry from Gram identity. -/
def liftIso : E ⊗₂[𝕜] F →ₗᵢ[𝕜] G :=
  (exists_liftIso f hf).choose

@[simp] lemma liftIso_tmul (x : E) (y : F) :
    liftIso f hf (x ⊗₂ₜ[𝕜] y) = f x y :=
  (exists_liftIso f hf).choose_spec x y

end

section
variable (hf : ∀ x x' y y', inner 𝕜 (f x y) (f x' y') =
  conj (inner 𝕜 x x' * inner 𝕜 y y'))
include hf

private lemma exists_liftIsoStar :
    ∃ g : E ⊗₂[𝕜] F →ₛₗᵢ[starRingEnd 𝕜] G, ∀ x y, g (x ⊗₂ₜ[𝕜] y) = f x y := by
  obtain ⟨g, hg⟩ := exists_semilinear_isometry_of_gram (starRingEnd 𝕜) (fun _ => rfl)
    (dense_span_tmul 𝕜 E F) (y := fun z => f z.1 z.2)
    (fun i j => by simp [hf])
  exact ⟨g, fun x y => hg (x, y)⟩

/-- Isometry from Gram identity (conjugate-linear version). -/
def liftIsoStar : E ⊗₂[𝕜] F →ₛₗᵢ[starRingEnd 𝕜] G :=
  (exists_liftIsoStar f hf).choose

@[simp] lemma liftIsoStar_tmul (x : E) (y : F) :
    liftIsoStar f hf (x ⊗₂ₜ[𝕜] y) = f x y :=
  (exists_liftIsoStar f hf).choose_spec x y

end

end

variable (𝕜 E F) in
/-- Swap factors. -/
def comm : E ⊗₂[𝕜] F ≃ₗᵢ[𝕜] F ⊗₂[𝕜] E :=
  .ofSurjective (liftIso (fun x y => y ⊗₂ₜ[𝕜] x) (by simp [mul_comm])) (by
    intro t
    induction t with
    | closed => exact (LinearIsometry.isometry _).isClosedEmbedding.isClosed_range
    | tmul y x => exact ⟨x ⊗₂ₜ[𝕜] y, by simp⟩
    | add _ _ hs ht =>
      obtain ⟨s, rfl⟩ := hs
      obtain ⟨t, rfl⟩ := ht
      exact ⟨s + t, map_add _ _ _⟩)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma comm_tmul (x : E) (y : F) :
    comm 𝕜 E F (x ⊗₂ₜ[𝕜] y) = y ⊗₂ₜ[𝕜] x := by
  simp [comm]

@[simp] lemma symm_comm : (comm 𝕜 E F).symm = comm 𝕜 F E := by
  ext t
  apply (comm 𝕜 E F).injective
  rw [LinearIsometryEquiv.apply_symm_apply]
  induction t with
  | closed =>
      exact isClosed_eq continuous_id ((comm 𝕜 E F).continuous.comp (comm 𝕜 F E).continuous)
  | tmul => simp
  | add _ _ hs ht => rw [map_add, map_add, ← hs, ← ht]

variable [CompleteSpace E]

variable (𝕜 E) in
/-- Left unitor. -/
def lid : 𝕜 ⊗₂[𝕜] E ≃ₗᵢ[𝕜] E :=
  .ofSurjective (liftIso (· • ·)
    (by simp [inner_smul_left, inner_smul_right]; intros; ring))
    (fun x => ⟨(1 : 𝕜) ⊗₂ₜ[𝕜] x, by simp⟩)

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma lid_tmul (c : 𝕜) (x : E) : lid 𝕜 E (c ⊗₂ₜ[𝕜] x) = c • x := by simp [lid]

@[simp] lemma lid_symm_apply (x : E) : (lid 𝕜 E).symm x = (1 : 𝕜) ⊗₂ₜ[𝕜] x := by
  apply (lid 𝕜 E).injective
  simp

variable (𝕜 E) in
/-- Right unitor. -/
def rid : E ⊗₂[𝕜] 𝕜 ≃ₗᵢ[𝕜] E :=
  (comm 𝕜 E 𝕜).trans (lid 𝕜 E)

@[simp] lemma rid_tmul (x : E) (c : 𝕜) : rid 𝕜 E (x ⊗₂ₜ[𝕜] c) = c • x := by simp [rid]

@[simp] lemma rid_symm_apply (x : E) : (rid 𝕜 E).symm x = x ⊗₂ₜ[𝕜] (1 : 𝕜) := by
  apply (rid 𝕜 E).injective
  simp

end OAI.NumberTheory.Langlands.HTensor
