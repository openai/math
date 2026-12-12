module

public import Mathlib.Algebra.Star.Pi
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arcs

open Matrix

abbrev Galois := ℂ ≃+* ℂ

variable {ι : Type*}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- Coordinatewise scalar automorphism as a semilinear equivalence. -/
def conjugateLinear (σ : Galois) : (ι → ℂ) ≃ₛₗ[(σ : ℂ →+* ℂ)] (ι → ℂ) where
  toFun := fun v => σ ∘ v
  invFun := fun v => σ.symm ∘ v
  left_inv _ := funext fun _ => σ.left_inv _
  right_inv _ := funext fun _ => σ.right_inv _
  map_add' _ _ := funext fun _ => map_add σ _ _
  map_smul' _ _ := funext fun _ => map_mul σ _ _

/-- Apply an automorphism to a subspace, via coordinates. -/
def conjugate (σ : Galois) :
    Submodule ℂ (ι → ℂ) ≃o Submodule ℂ (ι → ℂ) :=
  Submodule.orderIsoMapComap (conjugateLinear σ)

theorem coe_conjugate (σ : Galois) (V : Submodule ℂ (ι → ℂ)) :
    (conjugate σ V : Set (ι → ℂ)) = (σ ∘ ·) '' (V : Set (ι → ℂ)) := rfl

variable {σ τ : Galois} {U V : Submodule ℂ (ι → ℂ)} {x : ι → ℂ}

theorem mem_conjugate : x ∈ conjugate σ V ↔ σ.symm ∘ x ∈ V :=
  V.mem_map_equiv (e := conjugateLinear σ)

@[simp]
theorem comp_mem_conjugate : σ ∘ x ∈ conjugate σ V ↔ x ∈ V := by
  rw [mem_conjugate, show σ.symm ∘ σ ∘ x = x from funext fun _ => σ.left_inv _]

@[simp]
theorem conjugate_one (V : Submodule ℂ (ι → ℂ)) : conjugate 1 V = V :=
  Submodule.ext fun _ => mem_conjugate

theorem conjugate_mul (σ τ : Galois) (V : Submodule ℂ (ι → ℂ)) :
    conjugate (σ * τ) V = conjugate σ (conjugate τ V) := by
  ext x
  rw [mem_conjugate, mem_conjugate, mem_conjugate]; rfl

/-- Finite orbit under conjugation (for finite ι: definition over algebraic numbers). -/
def Algebraic (V : Submodule ℂ (ι → ℂ)) : Prop :=
  (Set.range fun σ => conjugate σ V).Finite

/-- The subspace is real, meaning defined over ℝ. -/
def RealSubspace (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ ⦃x⦄, x ∈ V → star x ∈ V

/-- All conjugate subspaces are real. -/
def FullyReal (V : Submodule ℂ (ι → ℂ)) : Prop :=
  ∀ σ, RealSubspace (conjugate σ V)

theorem FullyReal.real (h : FullyReal V) : RealSubspace V := by simpa using h 1

theorem Algebraic.conj (h : Algebraic V) (σ : Galois) :
    Algebraic (conjugate σ V) :=
  h.subset (by rintro _ ⟨τ, rfl⟩; exact ⟨_, conjugate_mul _ _ _⟩)

theorem FullyReal.conj (h : FullyReal V) (σ : Galois) :
    FullyReal (conjugate σ V) := by
  intro τ
  rw [← conjugate_mul]
  apply h

/-- Complex conjugation automorphism. -/
def conjugation : Galois where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' := map_mul (starRingEnd ℂ)
  map_add' := star_add

theorem realSubspace_iff : RealSubspace V ↔ conjugate conjugation V = V := by
  constructor
  · intro h
    ext x
    rw [mem_conjugate]
    change star x ∈ V ↔ _
    exact ⟨fun hx => star_star x ▸ h hx, fun hx => h hx⟩
  · intro h x hx
    rw [← h]
    exact (comp_mem_conjugate (σ := conjugation)).2 hx

variable {κ : Type*}

theorem conjugate_mulVec [Fintype ι] (σ : Galois) (A : Matrix κ ι ℂ) (x : ι → ℂ) :
    σ ∘ (A *ᵥ x) = A.map σ *ᵥ (σ ∘ x) :=
  funext ((σ : ℂ →+* ℂ).map_mulVec A x)

theorem conjugate_map [Fintype ι] (A : Matrix κ ι ℂ) (V : Submodule ℂ (ι → ℂ)) (σ : Galois) :
    conjugate σ (V.map A.mulVecLin) = (conjugate σ V).map (A.map σ).mulVecLin := by
  apply SetLike.coe_injective
  rw [coe_conjugate, Submodule.map_coe, Submodule.map_coe, coe_conjugate, Set.image_image,
    Set.image_image]
  apply Set.image_congr
  intro x _
  exact conjugate_mulVec σ A x

theorem RealSubspace.map [Fintype ι] (h : RealSubspace V)
    {A : Matrix κ ι ℂ} (ha : A.map star = A) :
    RealSubspace (V.map A.mulVecLin) := by
  rw [realSubspace_iff, conjugate_map, realSubspace_iff.1 h,
    show A.map conjugation = A from ha]

theorem Algebraic.map_of_finite [Fintype ι] (h : Algebraic V) {A : Matrix κ ι ℂ}
    (ha : (Set.range fun σ : Galois => A.map σ).Finite) :
    Algebraic (V.map A.mulVecLin) :=
  (Set.Finite.image2 (fun (A : Matrix κ ι ℂ) (V : Submodule ℂ (ι → ℂ)) => V.map A.mulVecLin)
    ha h).subset (by
      rintro _ ⟨σ, rfl⟩
      exact ⟨A.map σ, ⟨σ, rfl⟩, conjugate σ V, ⟨σ, rfl⟩, (conjugate_map A V σ).symm⟩)

theorem Algebraic.of_fixed (h : ∀ σ, conjugate σ V = V) :
    Algebraic V := by simp [Algebraic, h]

theorem FullyReal.of_fixed (h : ∀ σ, conjugate σ V = V) :
    FullyReal V := by simp [FullyReal, realSubspace_iff, h]

theorem Algebraic.map [Fintype ι] (h : Algebraic V)
    {A : Matrix κ ι ℂ} (ha : ∀ σ : Galois, A.map σ = A) :
    Algebraic (V.map A.mulVecLin) :=
  h.map_of_finite (by simp [ha])

theorem FullyReal.map [Fintype ι] (h : FullyReal V)
    {A : Matrix κ ι ℂ} (ha : ∀ σ : Galois, A.map σ = A) :
    FullyReal (V.map A.mulVecLin) := by
  intro σ
  rw [conjugate_map, ha]
  exact (h σ).map (ha conjugation)

theorem Algebraic.inf (hU : Algebraic U) (hV : Algebraic V) :
    Algebraic (U ⊓ V) :=
  (Set.Finite.image2 (· ⊓ ·) hU hV).subset (by
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, _, ⟨σ, rfl⟩, (map_inf (conjugate σ) U V).symm⟩)

theorem Algebraic.sup (hU : Algebraic U) (hV : Algebraic V) :
    Algebraic (U ⊔ V) :=
  (Set.Finite.image2 (· ⊔ ·) hU hV).subset (by
    rintro _ ⟨σ, rfl⟩
    exact ⟨_, ⟨σ, rfl⟩, _, ⟨σ, rfl⟩, (map_sup (conjugate σ) U V).symm⟩)

end OAI.NumberTheory.Transcendence.Arcs
