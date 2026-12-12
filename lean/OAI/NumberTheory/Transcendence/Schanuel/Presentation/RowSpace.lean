module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Radius

/-!
# Orthonormal rows and row-space inclusion

Rectangular matrices with orthonormal rows, and row-space inclusions.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

namespace TensorBound

variable {A B C X Y Z I J : Type}

/-- The rows of M are orthonormal. -/
def OrthonormalRows [Fintype A] [Fintype X] (M : Matrix X A ℂ) : Prop :=
  ∀ v, M *ᵥ (Mᴴ *ᵥ v) = v

section

variable [Fintype A] [Fintype X] [Fintype Y]
variable {M : Matrix X A ℂ}

lemma fresh_iff [DecidableEq X] : OrthonormalRows M ↔ M * Mᴴ = 1 := by
  simp only [OrthonormalRows, mulVec_mulVec]
  exact ⟨fun h => Matrix.ext_of_mulVec_single (fun x => by rw [h, one_mulVec]),
    fun h v => by rw [h, one_mulVec]⟩

lemma OrthonormalRows.eq [DecidableEq X] (h : OrthonormalRows M) : M * Mᴴ = 1 := fresh_iff.mp h

lemma OrthonormalRows.surj (h : OrthonormalRows M) : Surj M := fun v => ⟨_, h v⟩

lemma OrthonormalRows.one [DecidableEq X] : OrthonormalRows (1 : Matrix X X ℂ) := by
  simp [fresh_iff]

lemma OrthonormalRows.mul {U : Matrix Y X ℂ} (hu : OrthonormalRows U) (hm : OrthonormalRows M) : OrthonormalRows (U * M) := by
  intro v
  rw [conjTranspose_mul, ← mulVec_mulVec, ← mulVec_mulVec, hm, hu]

lemma OrthonormalRows.kron [Fintype B] {N : Matrix Y B ℂ} (hm : OrthonormalRows M) (hn : OrthonormalRows N) :
    OrthonormalRows (M ⊗ₖ N) := by
  rw [fresh_iff, conjTranspose_kronecker, ← mul_kronecker_mul, hm.eq, hn.eq, one_kronecker_one]

lemma OrthonormalRows.rows (hm : OrthonormalRows M) {f : Y → X} (hf : Injective f) :
    OrthonormalRows (M.submatrix f id) := by
  rw [fresh_iff]
  change (M * Mᴴ).submatrix f f = _
  ext a b
  simp [hm.eq, Matrix.one_apply, hf.eq_iff]

lemma OrthonormalRows.empty [IsEmpty X] : OrthonormalRows M := fun _ => funext isEmptyElim

end

/-- Row-space inclusion, bigger first. -/
def ContainsRows [Fintype A] (M : Matrix X A ℂ) (L : Matrix Y A ℂ) : Prop :=
  ∀ v, M *ᵥ v = 0 → L *ᵥ v = 0

section

variable [Fintype A] {M : Matrix X A ℂ} {L : Matrix Y A ℂ}

lemma ContainsRows.refl (M : Matrix X A ℂ) : ContainsRows M M := fun _ => id

lemma ContainsRows.mul [Fintype Y] (h : ContainsRows M L) (U : Matrix Z Y ℂ) : ContainsRows M (U * L) :=
  fun v hv => by rw [← mulVec_mulVec, h v hv, mulVec_zero]

lemma ContainsRows.rows (h : ContainsRows M L) (f : Z → Y) : ContainsRows M (L.submatrix f id) :=
  fun v hv => congrArg (· ∘ f) (h v hv)

lemma ContainsRows.factor [Fintype X] (h : ContainsRows M L) (hm : OrthonormalRows M) : L * Mᴴ * M = L := by
  have e (v) : (L * Mᴴ * M) *ᵥ v = L *ᵥ v := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← sub_eq_zero, ← mulVec_sub]
    apply h
    rw [mulVec_sub, hm, sub_self]
  exact Matrix.ext_of_mulVec_single (fun _ => e _)

lemma ContainsRows.kron [Fintype X] [Fintype B] [Fintype I] {N : Matrix I B ℂ}
    {K : Matrix J B ℂ} (h : ContainsRows M L) (k : ContainsRows N K) (hm : OrthonormalRows M) (hn : OrthonormalRows N) :
    ContainsRows (M ⊗ₖ N) (L ⊗ₖ K) := by
  rw [← h.factor hm, ← k.factor hn, mul_kronecker_mul]
  exact (ContainsRows.refl _).mul _

end

section

variable [Fintype I] [Nonempty I] {X Y : I → Type} {m : I → PortLayout}
variable (M : ∀ i, Matrix (X i) (m i).port ℂ)
variable (hm : ∀ i, Surj (M i))

include hm in
@[implicit_reducible] def stack : Gen (Sigma X) :=
  Gen.sigma fun i => ⟨m i, M i, hm i⟩

variable (L : ∀ i, Matrix (Y i) (m i).port ℂ) (hl : ∀ i, Surj (L i))

lemma ContainsRows.stack (h : ∀ i, ContainsRows (M i) (L i)) :
    ContainsRows (stack M hm).mat (stack L hl).mat := by
  let g : ∀ i, Gen (X i) := fun i => ⟨m i,M i,hm i⟩
  let f : ∀ i, Gen (Y i) := fun i => ⟨m i,L i,hl i⟩
  intro v hv
  ext ⟨i,y⟩
  refine (Gen.sigmaMat_mulVec f v i y).trans ?_
  exact congrFun (h i _ (funext fun a =>
    (Gen.sigmaMat_mulVec g v i a).symm.trans (congrFun hv ⟨i,a⟩))) y

end

section

variable [Fintype I] [Nonempty I] {X : I → Type} [∀ i, Fintype (X i)]
variable (g : ∀ i, Gen (X i))

lemma restrict_conj (v : Sigma X → ℂ) (i : I) :
    (((Gen.sigma g).mat)ᴴ *ᵥ v) ∘ PortLayout.tag (fun i => (g i).portLayout) i
      = (g i).matᴴ *ᵥ (v ∘ Sigma.mk i) := by
  ext p
  simp only [mulVec, Function.comp_apply, dotProduct, conjTranspose_apply]
  symm
  apply Fintype.sum_of_injective (Sigma.mk i) sigma_mk_injective
  · rintro ⟨j,y⟩ h
    rw [Gen.sigma_mat_eq_zero, star_zero, zero_mul]
    rintro ⟨q,e⟩
    have : i = j := congrArg Sigma.fst (PortLayout.tag_sigma_injective (fun i => (g i).portLayout)
      (a₁ := ⟨i,p⟩) (a₂ := ⟨j,q⟩) e.symm)
    subst j
    exact h ⟨_,rfl⟩
  · simp [Gen.sigma_mat_tag]

lemma OrthonormalRows.sigma (h : ∀ i, OrthonormalRows (g i).mat) : OrthonormalRows (Gen.sigma g).mat := by
  intro v
  ext ⟨i,x⟩
  refine (Gen.sigmaMat_mulVec g _ i x).trans ?_
  rw [restrict_conj, h i]
  rfl

end
