module

public import OAI.NumberTheory.Transcendence.Groups.Hodge.BoundsProj
public import OAI.NumberTheory.Transcendence.Shared.CDer
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-!
# Covariant differentiation and the Hodge filtration

A field derivation together with a connection matrix defines a
covariant derivative in coordinates. Its Griffiths transversality
descends along injective and surjective Hodge morphisms.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Groups Matrix

section

variable (D : CDer) {m n : Type} [Fintype n]

def covariantVectorDerivative (A : Matrix n n ℂ) (v : n → ℂ) : n → ℂ :=
  D ∘ v + A *ᵥ v

lemma derivation_comp_mulVec (M : Matrix m n ℂ) (v : n → ℂ) :
    D ∘ (M *ᵥ v) = M *ᵥ (D ∘ v) + (M.map D) *ᵥ v := by
  funext i
  simp [mulVec, dotProduct, D.leibniz, Finset.sum_add_distrib, mul_comm]

variable {A : Matrix n n ℂ} {B : Matrix m m ℂ} {M : Matrix m n ℂ} [Fintype m]

lemma covariantVectorDerivative_natural (h : M * A = M.map D + B * M) (v) :
    covariantVectorDerivative D B (M *ᵥ v) = M *ᵥ covariantVectorDerivative D A v := by
  rw [covariantVectorDerivative, covariantVectorDerivative, derivation_comp_mulVec, mulVec_add, mulVec_mulVec, mulVec_mulVec, h, add_mulVec,
    add_assoc]


lemma covariantVectorDerivative_natural_of_rational (h : M * A = B * M) (hr : IsRationalPoint ℚ M) (v) :
    covariantVectorDerivative D B (M *ᵥ v) = M *ᵥ covariantVectorDerivative D A v := by
  apply covariantVectorDerivative_natural
  rw [h]
  have z : M.map D = 0 := by
    obtain ⟨_, rfl⟩ := isRationalPoint_matrix_iff_range.mp hr
    ext i j
    exact D.map_algebraMap _
  rw [z, zero_add]

end

variable {K : IntermediateField ℚ ℂ} {n m : Type}
  [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

def IsGriffithsTransverseAlong (D : CDer) (X : RSys K HT n) (A : Matrix n n ℂ) : Prop :=
  ∀ p, ∀ v ∈ X.F id p, covariantVectorDerivative D A v ∈ X.F id (p-1)

variable {D : CDer} {X : RSys K HT n} {Y : RSys K HT m}
  {A : Matrix n n ℂ} {B : Matrix m m ℂ} {M : Matrix m n ℂ}

theorem IsGriffithsTransverseAlong.of_mono (hy : IsGriffithsTransverseAlong D Y B)
    (hx : X.Exhausts id)
    (h : X.IsHom Y M) (hi : Function.Injective M.mulVec)
    (hc : M * A = B * M) : IsGriffithsTransverseAlong D X A := by
  intro p
  rw [← h.comap_F_of_mono hx hi, ← h.comap_F_of_mono hx hi]
  intro v hv
  rw [Submodule.mem_comap, mulVecLin_apply, ← covariantVectorDerivative_natural_of_rational D hc h.rat]
  exact hy p _ hv

theorem IsGriffithsTransverseAlong.of_epi (g : IsGriffithsTransverseAlong D X A)
    (hx : X.Exhausts id)
    (h : X.IsHom Y M) (hs : Function.Surjective M.mulVec)
    (hc : M * A = B * M) : IsGriffithsTransverseAlong D Y B := by
  intro p
  rw [← h.map_F_of_epi hx hs, ← h.map_F_of_epi hx hs]
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨_, g p v hv, (covariantVectorDerivative_natural_of_rational D hc h.rat _).symm⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
