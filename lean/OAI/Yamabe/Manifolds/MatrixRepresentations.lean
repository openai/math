module

public import OAI.Yamabe.Manifolds.MatrixHom
public import OAI.Yamabe.Manifolds.MatrixOrthogonalization

namespace OAI

/-!
# Matrix representation constructors
-/

public noncomputable section

namespace Yamabe.Manifolds
open Function Module
open scoped Yamabe.NormedInstances

universe u

variable {G : Type u} [Group G] [TopologicalSpace G] [Space G]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace SmoothGroupHom

variable (ρ : G →G (E ≃L[ℝ] E))

/-- If the representation already preserves norm. -/
@[expose]
def toOrthogonal (hn : ∀ g x, ‖ρ g x‖ = ‖x‖) : G →G (E ≃ₗᵢ[ℝ] E) where
  toFun g := ⟨(ρ g).toLinearEquiv, hn g⟩
  map_one' := by ext x; change ρ 1 x = x; rw [map_one]; rfl
  map_mul' g h := by
    ext x; change ρ _ x = ρ g (ρ h x)
    rw [map_mul]; rfl
  smooth' := (smooth_induced_iff isInducing_isom_cle).mpr ρ.smooth

@[simp] theorem toOrthogonal_coe (hn) (g : G) :
    (ρ.toOrthogonal hn g : E ≃L[ℝ] E) = ρ g := rfl

@[simp] theorem toOrthogonal_apply (hn) (g : G) (x : E) :
    ρ.toOrthogonal hn g x = ρ g x := rfl

theorem injective_toOrthogonal (hn) (hi : Injective ρ) :
    Injective (ρ.toOrthogonal hn) :=
  fun _ _ e => hi (congrArg (fun p : E ≃ₗᵢ[ℝ] E => (p : E ≃L[ℝ] E)) e)

end SmoothGroupHom

/-- Orthogonalization in any Euclidean space of the right dimension. -/
theorem exists_orthogonal_rep
    (A : G →* (E →L[ℝ] E)) (hs : Smooth ⊤ A)
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    (he : ∃ e : E ≃L[ℝ] F, ∀ g x, ‖e (A g x)‖ = ‖e x‖) :
    ∃ (e : E ≃L[ℝ] F) (ρ : G →G (F ≃ₗᵢ[ℝ] F)), ∀ g, ρ.matrix g = e.arrowCongr e (A g) := by
  obtain ⟨e,hn⟩ := he
  let B : G →* (F →L[ℝ] F) := {
    toFun g := e.arrowCongr e (A g)
    map_one' := by ext; simp
    map_mul' := by intros; ext; simp
  }
  have sm : Smooth ⊤ B := (Smooth.of_contDiff (e.arrowCongr e).contDiff).comp hs
  have norm g x : ‖B g x‖ = ‖x‖ := by
    change ‖e (A g (e.symm x))‖ = _
    rw [hn, e.apply_symm_apply]
  exact ⟨e, SmoothGroupHom.ofMatrix B sm norm, fun _ => rfl⟩

namespace FaithfulMatrixRep

private abbrev Target.{w,v} (E : Type v) [AddCommGroup E] [Module ℝ E] :=
  EuclideanSpace ℝ (ULift.{w} (Fin (finrank ℝ E)))

private theorem exists_aux (A : G →* (E →L[ℝ] E)) (hs : Smooth ⊤ A) (hi : Injective A)
    (he : ∃ e : E ≃L[ℝ] (Target.{u} E), ∀ g x, ‖e (A g x)‖ = ‖e x‖) :
    Nonempty (FaithfulMatrixRep G) := by
  obtain ⟨e,ρ,h⟩ := exists_orthogonal_rep A hs he
  refine ⟨{ Carrier := Target.{u} E, modelRep := ρ, injective := fun x y he => ?_ }⟩
  apply hi
  apply (e.arrowCongr e).injective
  rw [← h, ← h]
  exact congrArg (fun i : Target E ≃ₗᵢ[ℝ] Target E => (i : Target E →L[ℝ] Target E)) he

variable [FiniteDimensional ℝ E]

/-- Build by averaging. -/
@[implicit_reducible]
def ofCompact [CompactSpace G] [IsTopologicalGroup G]
    (A : G →* (E →L[ℝ] E)) (hs : Smooth ⊤ A) (hi : Injective A) : FaithfulMatrixRep G :=
  Classical.choice (exists_aux A hs hi (invariant_equiv A hs.continuous (by simp [Target])))

/-- Build from any faithful finite dimensional smooth representation
of a compact smooth group. -/
@[implicit_reducible]
def ofInjective [CompactSpace G] [IsTopologicalGroup G]
    (ρ : G →G (E ≃L[ℝ] E)) (hi : Injective ρ) : FaithfulMatrixRep G :=
  let A : G →* (E →L[ℝ] E) := {
    toFun g := ρ g
    map_one' := by rw [map_one]; rfl
    map_mul' := by intros; rw [map_mul]; rfl
  }
  ofCompact A ((smooth_induced continuous_clePair).comp ρ.smooth).fst
    (fun _ _ e => hi (ContinuousLinearEquiv.ext (funext (fun x => DFunLike.congr_fun e x))))

omit [TopologicalSpace G] [Space G] in
private theorem iso_aux (A : G →* (E →L[ℝ] E)) (hn : ∀ g x, ‖A g x‖ = ‖x‖) :
    ∃ e : E ≃L[ℝ] (Target.{u} E), ∀ g x, ‖e (A g x)‖ = ‖e x‖ := by
  let i : (E ≃ₗᵢ[ℝ] E) →* (E →L[ℝ] E) := ⟨⟨fun a => a, rfl⟩, fun _ _ => rfl⟩
  let : IsTopologicalGroup (E ≃ₗᵢ[ℝ] E) := {
    continuous_inv := isometry_isom_symm.continuous
    continuous_mul := isometry_isom.isEmbedding.continuous_iff.mpr
      ((continuous_isom.comp continuous_fst).mul (continuous_isom.comp continuous_snd))
  }
  obtain ⟨e,he⟩ := invariant_equiv (F := Target.{u} E) i continuous_isom (by simp [Target])
  refine ⟨e, fun g x => ?_⟩
  let b : E →ₗᵢ[ℝ] E := ⟨(A g).toLinearMap, hn g⟩
  exact he (.ofSurjective b (b.toLinearMap.surjective_of_injective b.injective)) x

/-- If the original representation preserves norm, compactness of the group
is not needed. -/
@[implicit_reducible]
def ofIsometric (A : G →* (E →L[ℝ] E)) (hs : Smooth ⊤ A)
    (hn : ∀ g x, ‖A g x‖ = ‖x‖) (hi : Injective A) : FaithfulMatrixRep G :=
  Classical.choice (exists_aux A hs hi (iso_aux A hn))

end FaithfulMatrixRep
end Yamabe.Manifolds

end

end OAI
