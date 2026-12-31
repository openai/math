module

public import OAI.NumberTheory.Langlands.MatrixLieAlgebra
import OAI.NumberTheory.Langlands.PeterWeyl
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Matrix Lie group instances

-/

open Filter Topology

public section

namespace OAI.NumberTheory.Langlands

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]

namespace IsMatrixLie

private lemma norm_sq_sub_one {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {x : A} (hx : ‖x - 1‖ < 1 / 2) : 3 / 2 * ‖x - 1‖ ≤ ‖x ^ 2 - 1‖ := by
  have h := norm_sub_le (x ^ 2 - 1) ((x - 1) * (x - 1))
  rw [show x ^ 2 - 1 - (x - 1) * (x - 1) = (2 : ℝ) • (x - 1) by
    rw [two_smul]; noncomm_ring, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
  linarith [norm_mul_le (x - 1) (x - 1),
    mul_le_mul_of_nonneg_right hx.le (norm_nonneg (x - 1))]

private lemma alg_nss {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (ρ : G →* A) (h : IsEmbedding ρ) : IsLie G := by
  have hc := (h.continuous.sub (continuous_const (y := 1))).norm
  refine ⟨{x | ‖ρ x - 1‖ < 1 / 2},
    (isOpen_lt hc continuous_const).mem_nhds (by simp), fun K hK ↦ ?_⟩
  let d (x : K) := ‖ρ x - 1‖
  have hd (x : K) : d x < 1 / 2 := hK x.2
  let s := ⨆ x, d x
  have hs (x : K) : d x ≤ s :=
    le_ciSup (show BddAbove (Set.range d) from ⟨1 / 2, by rintro _ ⟨y, rfl⟩; exact (hd y).le⟩) x
  have hle : s ≤ 2 / 3 * s := by
    apply ciSup_le
    intro x
    have h' : 3 / 2 * d x ≤ d (x ^ 2) := by
      unfold d
      rw [SubgroupClass.coe_pow, map_pow]
      exact norm_sq_sub_one (hd x)
    linarith [hs (x ^ 2)]
  apply K.eq_bot_iff_forall.mpr
  intro x hx
  refine h.injective ?_
  rw [map_one, ← sub_eq_zero, ← norm_le_zero_iff]
  exact (hs ⟨x, hx⟩).trans (by linarith)

variable (A : Type*) [Ring A] [TopologicalSpace A] [Algebra ℝ A]
  [IsTopologicalRing A] [ContinuousSMul ℝ A] [FiniteDimensional ℝ A] [T2Space A]

lemma algebra_embedding :
    ∃ (n : ℕ) (j : A →ₐ[ℝ] Matrix (Fin n) (Fin n) ℂ), IsClosedEmbedding j := by
  let f := LinearMap.toMatrixAlgEquiv (Module.finBasis ℝ A)
  let g := Algebra.ofId ℝ ℂ
  have hg : Function.Injective g := g.injective
  let j := g.mapMatrix.comp (f.toAlgHom.comp (Algebra.lmul ℝ A))
  refine ⟨_, j, LinearMap.isClosedEmbedding_of_injective (f := j.toLinearMap) ?_⟩
  rw [LinearMap.ker_eq_bot]
  intro x y e
  apply Algebra.lmul_injective (R := ℝ)
  apply f.injective
  ext a b
  exact hg (congrArg (fun M ↦ M a b) e)

variable {A}

open scoped Matrix.Norms.Operator in
lemma of_alg_embedding [IsTopologicalGroup G] [LocallyCompactSpace G]
    (ρ : G →* A) (h : IsEmbedding ρ) : IsMatrixLie G := by
  obtain ⟨n, j, hj⟩ := algebra_embedding A
  let τ := j.toMonoidHom.comp ρ
  have hτ : IsEmbedding τ := hj.isEmbedding.comp h
  have := alg_nss τ hτ
  have := hτ.t2Space
  have : SecondCountableTopology (Matrix (Fin n) (Fin n) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin n → Fin n → ℂ))
  have := hτ.secondCountableTopology
  exact { embedding := ⟨n, τ, hτ⟩ }

lemma of_embedding [IsTopologicalGroup G] [LocallyCompactSpace G]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : G →* Matrix ι ι ℂ)
    (h : IsEmbedding ρ) : IsMatrixLie G :=
  of_alg_embedding ρ h

lemma of_isClosedEmbedding [IsTopologicalGroup G] [IsMatrixLie H]
    (f : G →* H) (h : IsClosedEmbedding f) : IsMatrixLie G := by
  obtain ⟨n, ρ, hρ⟩ := embedding (G := H)
  have := h.locallyCompactSpace
  exact of_embedding (ρ.comp f) (hρ.comp h.isEmbedding)

variable (G) in
lemma _root_.OAI.NumberTheory.Langlands.IsCompactLie.unitary_embedding [IsCompactLie G] :
    ∃ S : MatLie.Emb G, S.Unitary := by
  obtain ⟨X, hX⟩ := exists_urep_injective G
  exact ⟨⟨_, X.ρ, (X.continuous_ρ.isClosedEmbedding hX).isEmbedding⟩, X.unitary⟩

instance (priority := 80) [IsCompactLie G] : IsMatrixLie G := by
  obtain ⟨S, -⟩ := IsCompactLie.unitary_embedding G
  exact of_embedding S.ρ S.embedding

instance [IsMatrixLie G] [IsMatrixLie H] : IsMatrixLie (G × H) := by
  obtain ⟨_, ρ, hρ⟩ := embedding (G := G)
  obtain ⟨_, σ, hσ⟩ := embedding (G := H)
  exact of_alg_embedding (ρ.prodMap σ) (hρ.prodMap hσ)

instance [IsMatrixLie G] (H : Subgroup G) [hc : IsClosed (H : Set G)] :
    IsMatrixLie H :=
  of_isClosedEmbedding H.subtype hc.isClosedEmbedding_subtypeVal

instance {ι : Type*} [Finite ι] {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] [∀ i, IsMatrixLie (G i)] :
    IsMatrixLie (∀ i, G i) := by
  choose n ρ h using fun i ↦ embedding (G := G i)
  exact of_alg_embedding (MonoidHom.pi (fun i ↦ (ρ i).comp (Pi.evalMonoidHom G i)))
    (IsEmbedding.piMap h)

instance : IsMatrixLie (Multiplicative ℝ) :=
  of_alg_embedding
    (A := ℝ) ⟨⟨fun t ↦ Real.exp t.toAdd, Real.exp_zero⟩, fun _ _ ↦ Real.exp_add ..⟩
    (Real.expPartialHomeomorph.isOpenEmbedding rfl).isEmbedding

end IsMatrixLie

end OAI.NumberTheory.Langlands
