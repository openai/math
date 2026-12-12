module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Rational
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient

/-!
# Graphs of matrices
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

section

variable {R n m : Type*} [CommRing R]
variable [DecidableEq n] [Fintype n]

/-- Graph of the linear map defined by a matrix. -/
def matGraph (f : Matrix m n R) : Submodule R (n ⊕ m → R) :=
  (fromRows (1 : Matrix n n R) f).mulVecLin.range

variable {f g : Matrix m n R}

lemma mem_matGraph {z : n ⊕ m → R} :
    z ∈ matGraph f ↔ f *ᵥ (z ∘ Sum.inl) = z ∘ Sum.inr := by
  rw [matGraph, LinearMap.mem_range]
  simp_rw [mulVecLin_apply, fromRows_mulVec, one_mulVec]
  constructor
  · rintro ⟨x, rfl⟩; rfl
  · intro h
    exact ⟨_, by rw [h]; funext i; cases i <;> rfl⟩

lemma elim_mem_matGraph {x : n → R} {y : m → R} :
    Sum.elim x y ∈ matGraph f ↔ f *ᵥ x = y :=
  mem_matGraph

lemma matGraph_le_iff : matGraph f ≤ matGraph g ↔ f = g := by
  refine ⟨fun h => ?_, fun he => he ▸ le_rfl⟩
  rw [ext_iff_mulVec]
  exact fun x => (elim_mem_matGraph.mp (h (elim_mem_matGraph.mpr rfl))).symm

lemma matGraph_injective : Function.Injective (matGraph : Matrix m n R → _) :=
  fun _ _ he => matGraph_le_iff.mp he.le

variable [DecidableEq m] [Fintype m]

lemma glSub_matGraph (a : GL n R) (b : GL m R) (f : Matrix m n R) :
    glSub (glSum (a, b)) (matGraph f) = matGraph (b.val * f * (a⁻¹).val) := by
  refine msq_glSub_range (a := a) (msq_fromRows (msq_id _) ?_)
  rw [Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]

lemma glSub_matGraph_iff {a : GL n R} {b : GL m R} :
    glSub (glSum (a, b)) (matGraph f) = matGraph g ↔ g * a.val = b.val * f := by
  rw [glSub_matGraph, matGraph_injective.eq_iff]
  constructor
  · intro h
    rw [← h, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one]
  · intro h
    rw [← h, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

lemma matStable_matGraph_iff {a : GL n R} {b : GL m R} :
    MatStable (glSum (a, b)).val (matGraph f) ↔ f * a.val = b.val * f := by
  rw [matStable_iff_glSub, glSub_matGraph_iff]

end

variable {n m : Type} [DecidableEq n] [Fintype n]

lemma twistSub_matGraph (σ : GalC) (f : Matrix m n ℂ) :
    twistSub σ (matGraph f) = matGraph (twist σ f) := by
  rw [matGraph, matGraph, twistSub_range, twist_fromRows, twist_one]

lemma definedOver_matGraph_iff {K : Type} [Field K] [Algebra K ℂ] {f : Matrix m n ℂ} :
    DefinedOver K (matGraph f : Set (n ⊕ m → ℂ)) ↔ IsRationalPoint K f := by
  simp only [definedOver_iff_twistSub, twistSub_matGraph, matGraph_injective.eq_iff]
  rfl

namespace RSys

variable {K : IntermediateField ℚ ℂ} {I : Type*} [DecidableEq m] [Fintype m]
  {X : RSys K I n} {Y : RSys K I m}

lemma dRSub_matGraph (X : RSys K I n) (Y : RSys K I m) (f : Matrix m n ℂ) :
    (X.sum Y).dRSub (matGraph f) = matGraph (X.dR Y f) :=
  glSub_matGraph ..

lemma isSub_matGraph_iff {f : Matrix m n ℂ} :
    (X.sum Y).IsSub (matGraph f) ↔ X.IsHom Y f :=
  isHom_iff_graph.symm

end RSys
end OAI.NumberTheory.Transcendence.Groups
