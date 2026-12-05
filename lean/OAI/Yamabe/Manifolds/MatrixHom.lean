module

public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothHom
public import OAI.Yamabe.Manifolds.LieIsometries
public import Mathlib.Topology.MetricSpace.Thickening
public import OAI.Yamabe.Manifolds.SmoothGroupHom.SmoothGroups

namespace OAI

/-!
# Groups with a faithful matrix representation

`FaithfulMatrixRep G` supplies a faithful smooth representation on a finite-dimensional
inner product space, preserving that inner product. No regularity of the inverse
is required: it follows in the application of a compact Lie group.
-/

@[expose] public noncomputable section

namespace Yamabe.Manifolds

open Function Set Metric
open scoped Yamabe.NormedInstances

universe u v

/-- A chosen faithful smooth representation by orthogonal matrices. -/
class FaithfulMatrixRep (G : Type u) [outParam (Group G)] [outParam (TopologicalSpace G)]
    [outParam (Space G)] where
  Carrier : Type u
  [normed : NormedAddCommGroup Carrier]
  [inner : InnerProductSpace ℝ Carrier]
  [finiteDimensional : FiniteDimensional ℝ Carrier]
  modelRep : G →G (Carrier ≃ₗᵢ[ℝ] Carrier)
  injective : Injective modelRep

attribute [implicit_reducible] FaithfulMatrixRep.normed FaithfulMatrixRep.inner FaithfulMatrixRep.Carrier
attribute [instance] FaithfulMatrixRep.normed FaithfulMatrixRep.inner FaithfulMatrixRep.finiteDimensional

variable {G : Type u} [Group G] [TopologicalSpace G] [Space G]
  {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Matrices in the endomorphism algebra. -/
def SmoothGroupHom.matrix (ρ : G →G (E ≃ₗᵢ[ℝ] E)) : G →* (E →L[ℝ] E) where
  toFun g := ρ g
  map_one' := by rw [map_one]; rfl
  map_mul' := by intros; rw [map_mul]; rfl

@[simp] theorem SmoothGroupHom.matrix_apply (ρ : G →G (E ≃ₗᵢ[ℝ] E)) (g : G) (x : E) :
    ρ.matrix g x = ρ g x := rfl

theorem SmoothGroupHom.matrix_injective {ρ : G →G (E ≃ₗᵢ[ℝ] E)} (h : Injective ρ) :
    Injective ρ.matrix := fun _ _ he => h (injective_isom he)

namespace FaithfulMatrixRep

variable (G) [FaithfulMatrixRep G]

abbrev Mat := Carrier G →L[ℝ] Carrier G

/-- The chosen representation (`modelRep`, explicit group argument). -/
abbrev rep : G →G (Carrier G ≃ₗᵢ[ℝ] Carrier G) := modelRep

/-- Faithful smooth homomorphism into a finite-dimensional matrix algebra. -/
abbrev mat : G →* Mat G := (rep G).matrix

theorem mat_injective : Injective (mat G) := SmoothGroupHom.matrix_injective injective

end FaithfulMatrixRep

/-- A smooth retraction near the compact matrix group, equivariant even with
respect to the orthogonal normalizer. -/
structure MatrixTube (ρ : G →G (E ≃ₗᵢ[ℝ] E)) where
  radius : ℝ
  pos : 0 < radius
  proj : (E →L[ℝ] E) → G
  smooth {x} : x ∈ thickening radius (range ρ.matrix) → SmoothAt ⊤ proj x
  left_inv (g : G) : proj (ρ.matrix g) = g
  preserves (a b : E ≃ₗᵢ[ℝ] E) (h : ∀ g : G, a * ρ g * b ∈ range ρ)
    {x} (hx : x ∈ thickening radius (range ρ.matrix)) :
    (a : E →L[ℝ] E) * x * (b : E →L[ℝ] E) ∈ thickening radius (range ρ.matrix)
  equivariant (a b : E ≃ₗᵢ[ℝ] E) (h : ∀ g : G, a * ρ g * b ∈ range ρ)
    {x} (hx : x ∈ thickening radius (range ρ.matrix)) :
    ρ (proj ((a : E →L[ℝ] E) * x * (b : E →L[ℝ] E))) = a * ρ (proj x) * b

namespace MatrixTube

attribute [simp] left_inv

variable {ρ : G →G (E ≃ₗᵢ[ℝ] E)} (t : MatrixTube ρ) {x : E →L[ℝ] E}

abbrev domain := thickening t.radius (range ρ.matrix)

theorem isOpen : IsOpen t.domain := isOpen_thickening

theorem matrix_mem (g : G) : ρ.matrix g ∈ t.domain := self_subset_thickening t.pos _ ⟨_, rfl⟩

include t in
theorem injective : Injective ρ :=
  fun g h e => (t.left_inv g).symm.trans (by
    change t.proj (ρ g) = h
    rw [e]; exact t.left_inv h)

private theorem closed_lr (g h k : G) : ρ g * ρ k * ρ h ∈ range ρ :=
  ⟨_, by rw [← map_mul, ← map_mul]⟩

theorem left_right_mem (g h : G) (hx : x ∈ t.domain) :
    ρ.matrix g * x * ρ.matrix h ∈ t.domain :=
  t.preserves _ _ (closed_lr g h) hx

theorem left_right (g h : G) (hx : x ∈ t.domain) :
    t.proj (ρ.matrix g * x * ρ.matrix h) = g * t.proj x * h := by
  apply t.injective
  rw [map_mul, map_mul]
  exact t.equivariant _ _ (closed_lr g h) hx

theorem left_mul_mem (g : G) (hx : x ∈ t.domain) : ρ.matrix g * x ∈ t.domain := by
  simpa using t.left_right_mem g 1 hx
theorem right_mul_mem (g : G) (hx : x ∈ t.domain) : x * ρ.matrix g ∈ t.domain := by
  simpa using t.left_right_mem 1 g hx
theorem left_mul (g : G) (hx : x ∈ t.domain) : t.proj (ρ.matrix g * x) = g * t.proj x := by
  simpa using t.left_right g 1 hx
theorem right_mul (g : G) (hx : x ∈ t.domain) : t.proj (x * ρ.matrix g) = t.proj x * g := by
  simpa using t.left_right 1 g hx

end MatrixTube

end Yamabe.Manifolds

end
end OAI

namespace OAI

/-!
# Matrix homomorphisms
-/

@[expose] public noncomputable section

namespace Yamabe.Manifolds

open Function Set

open scoped Yamabe.NormedInstances

variable {G E : Type*} [Group G] [TopologicalSpace G] [Space G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem SmoothGroupHom.smooth_matrix (ρ : G →G (E ≃ₗᵢ[ℝ] E)) : Smooth ⊤ ρ.matrix :=
  ((smooth_induced continuous_clePair).comp
    ((smooth_induced continuous_isom_cle).comp ρ.smooth)).fst

theorem SmoothGroupHom.smoothWithin_matrix {X : Type*} [TopologicalSpace X] [Space X]
    {n : ℕ∞} {s : Set X} {x : X}
    (ρ : G →G (E ≃ₗᵢ[ℝ] E)) {f : X → G} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => ρ.matrix (f y)) s x :=
  (ρ.smooth_matrix.of_le le_top).comp_smoothWithin hf

namespace SmoothGroupHom

omit [Group G] in
theorem smooth_iso [CompleteSpace E] (f : G → (E ≃ₗᵢ[ℝ] E))
    (hs : Smooth ⊤ (fun g => (f g : E →L[ℝ] E))) : Smooth ⊤ f := by
  let ad : (E →L[ℝ] E) ≃ₗᵢ[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.adjoint
  have hi : Smooth ⊤ (fun g => ((f g).symm : E →L[ℝ] E)) := by
    rw [← show ad ∘ (fun g => (f g : E →L[ℝ] E)) = _ from
      funext (fun g => (f g).adjoint_eq_symm)]
    exact (Smooth.of_contDiff ad.toContinuousLinearEquiv.contDiff).comp hs
  exact (smooth_induced_iff isInducing_isom_cle).mpr
    ((smooth_induced_iff isEmbedding_clePair.isInducing).mpr (hs.prodMk hi))

section
variable [CompleteSpace E] (A : G →* (E →L[ℝ] E)) (hs : Smooth ⊤ A) (hn : ∀ g x, ‖A g x‖ = ‖x‖)

/-- Orthogonal representation constructor. -/
def ofMatrix : G →G (E ≃ₗᵢ[ℝ] E) where
  toFun g := {
    __ := (A g).toLinearMap
    invFun := A g⁻¹
    left_inv x := by
      change (A _ * A g) x = x
      rw [← map_mul, inv_mul_cancel, map_one]; rfl
    right_inv x := by
      change (A g * A _) x = x
      rw [← map_mul, mul_inv_cancel, map_one]; rfl
    norm_map' := hn g
  }
  map_one' := injective_isom (map_one A)
  map_mul' g h := injective_isom (map_mul A g h)
  smooth' := smooth_iso _ hs

@[simp] theorem ofMatrix_apply (g : G) (x : E) :
    ofMatrix A hs hn g x = A g x := rfl

@[simp] theorem matrix_ofMatrix : (ofMatrix A hs hn).matrix = A := by
  ext; rfl

theorem injective_ofMatrix (h : Injective A) : Injective (ofMatrix A hs hn) :=
  fun _ _ e => h (congrArg (fun i : E ≃ₗᵢ[ℝ] E => (i : E →L[ℝ] E)) e)

end
end SmoothGroupHom

theorem FaithfulMatrixRep.smooth_mat (G : Type*) [Group G] [TopologicalSpace G] [Space G]
    [FaithfulMatrixRep G] :
    Smooth ⊤ (FaithfulMatrixRep.mat G) := (FaithfulMatrixRep.rep G).smooth_matrix

theorem FaithfulMatrixRep.smoothWithin_mat [FaithfulMatrixRep G] {X : Type*}
    [TopologicalSpace X] [Space X]
    {n : ℕ∞} {s : Set X} {x : X} {f : X → G} (hf : SmoothWithin n f s x) :
    SmoothWithin n (fun y => FaithfulMatrixRep.mat G (f y)) s x :=
  ((FaithfulMatrixRep.smooth_mat G).of_le le_top).comp_smoothWithin hf

end Yamabe.Manifolds

end

end OAI
