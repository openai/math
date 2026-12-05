module

public import Mathlib.Analysis.InnerProductSpace.Spectrum

namespace OAI

/-!
# Finite spectral projection helper for slice modes
-/

noncomputable section

namespace Yamabe.TorusCap
public section

open Module End
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [FiniteDimensional ℝ V]
variable {A : V →L[ℝ] V} {s : Set ℝ} {μ : ℝ}

/-- Reduce an additive property to eigenvectors. -/
@[elab_as_elim]
lemma eigen_induction (hA : A.IsSymmetric) {motive : V → Prop} (x : V)
    (eig : ∀ v (μ : ℝ), A v = μ • v → motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive x := by
  have hx : x ∈ ⨆ μ, eigenspace A.toLinearMap (μ : ℝ) := by
    rw [Submodule.orthogonal_eq_bot_iff.mp hA.orthogonalComplement_iSup_eigenspaces_eq_bot]
    exact Submodule.mem_top
  exact Submodule.iSup_induction _ (motive := motive) hx
    (fun μ v h => eig v μ (mem_eigenspace_iff.mp h))
    (eig 0 0 (by simp)) add

/-- Orthogonal projection onto the sum of eigenspaces with eigenvalue in `s`. -/
def spectralProjection (A : V →L[ℝ] V) (s : Set ℝ) : V →L[ℝ] V :=
  (⨆ μ : s, eigenspace A.toLinearMap (μ : ℝ)).starProjection

lemma spectralProjection_symm (A : V →L[ℝ] V) (s : Set ℝ) : (spectralProjection A s).IsSymmetric :=
  Submodule.starProjection_isSymmetric _

lemma inner_spectralProjection (A : V →L[ℝ] V) (s : Set ℝ) (v w : V) :
    ⟪spectralProjection A s v, w⟫ = ⟪v, spectralProjection A s w⟫ :=
  spectralProjection_symm A s v w

lemma norm_spectralProjection_le (A : V →L[ℝ] V) (s : Set ℝ) : ‖spectralProjection A s‖ ≤ 1 :=
  Submodule.starProjection_norm_le _

@[simp]
lemma spectralProjection_self (A : V →L[ℝ] V) (s : Set ℝ) (v : V) : spectralProjection A s
    (spectralProjection A s v) = spectralProjection A s v :=
  Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem ..)

lemma spectralProjection_yes (_hA : A.IsSymmetric) {v : V} (hv : A v = μ • v) (h : μ ∈ s) :
    spectralProjection A s v = v := by
  rw [spectralProjection, Submodule.starProjection_eq_self_iff]
  exact le_iSup (fun ν : s => eigenspace A.toLinearMap (ν : ℝ)) ⟨μ, h⟩ (mem_eigenspace_iff.mpr hv)

lemma spectralProjection_no (hA : A.IsSymmetric) {v : V} (hv : A v = μ • v) (h : μ ∉ s) :
    spectralProjection A s v = 0 := by
  rw [spectralProjection, Submodule.starProjection_apply_eq_zero_iff, ← Submodule.iInf_orthogonal,
    Submodule.mem_iInf]
  rintro ⟨ν, hν⟩ w hw
  have hne : ν ≠ μ := fun e => h (e ▸ hν)
  exact hA.orthogonalFamily_eigenspaces hne ⟨w, hw⟩ ⟨v, mem_eigenspace_iff.mpr hv⟩

lemma spectralProjection_eigen (hA : A.IsSymmetric) {v : V} (hv : A v = μ • v) [Decidable (μ ∈ s)] :
    spectralProjection A s v = if μ ∈ s then v else 0 := by
  split
  · exact spectralProjection_yes hA hv ‹_›
  · exact spectralProjection_no hA hv ‹_›

lemma spectralProjection_inter (hA : A.IsSymmetric) (s t : Set ℝ) (x : V) :
    spectralProjection A s (spectralProjection A t x) = spectralProjection A (s ∩ t) x := by
  classical
  refine eigen_induction hA x ?_ ?_
  · intro v μ hv
    rw [spectralProjection_eigen hA hv (s := t), spectralProjection_eigen hA hv (s := s ∩ t)]
    split_ifs <;> simp_all [spectralProjection_eigen hA hv]
  · intro v w hv hw; rw [map_add, map_add, map_add, hv, hw]

lemma spectralProjection_disjoint (hA : A.IsSymmetric) {s t : Set ℝ} (hd : Disjoint s t) (x : V) :
    spectralProjection A s (spectralProjection A t x) = 0 := by
  rw [spectralProjection_inter hA, Set.disjoint_iff_inter_eq_empty.mp hd]
  refine eigen_induction hA x (fun _ _ hv => spectralProjection_no hA hv (Set.notMem_empty _)) ?_
  intro v w hv hw; rw [map_add, hv, hw, add_zero]

lemma spectralProjection_pos_neg_zero (hA : A.IsSymmetric) (x : V) :
    spectralProjection A (Set.Ioi 0) x + spectralProjection A (Set.Iio 0) x + spectralProjection A {0} x = x := by
  classical
  refine eigen_induction hA x ?_ ?_
  · intro v μ hv
    rcases lt_trichotomy μ 0 with h | rfl | h
    · simp [spectralProjection_eigen hA hv, h, h.ne, h.not_gt]
    · simp [spectralProjection_eigen hA hv]
    · simp [spectralProjection_eigen hA hv, h, h.ne', h.not_gt]
  · intro v w hv hw
    rw [map_add, map_add, map_add, add_add_add_comm (spectralProjection _ _ v) (spectralProjection _ _ w),
      add_add_add_comm _ _ (spectralProjection _ _ v), hv, hw]

lemma apply_spectralProjection_singleton (hA : A.IsSymmetric) (μ : ℝ) (x : V) :
    A (spectralProjection A {μ} x) = μ • spectralProjection A {μ} x := by
  refine eigen_induction hA x ?_ ?_
  · intro v ν hv
    by_cases h : ν = μ
    · subst μ; rw [spectralProjection_yes hA hv (Set.mem_singleton ν), hv]
    · rw [spectralProjection_no hA hv (mt Set.mem_singleton_iff.mp h), map_zero, smul_zero]
  · intro v w hv hw; rw [map_add, map_add, smul_add, hv, hw]

lemma apply_spectralProjection_zero (hA : A.IsSymmetric) (x : V) : A
    (spectralProjection A {0} x) = 0 :=
  (apply_spectralProjection_singleton hA 0 x).trans (zero_smul _ _)

lemma spectralProjection_zero_mem (hA : A.IsSymmetric) (x : V) : spectralProjection A
    {0} x = x ↔ A x = 0 := by
  constructor
  · intro h; rw [← h, apply_spectralProjection_zero hA]
  · intro h; exact spectralProjection_yes hA (h.trans (zero_smul ℝ x).symm) (Set.mem_singleton 0)

lemma spectralProjection_map {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {B : W →L[ℝ] W} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (T : V →L[ℝ] W) (h : ∀ v, B (T v) = T (A v)) (s : Set ℝ) (x : V) :
    spectralProjection B s (T x) = T (spectralProjection A s x) := by
  classical
  refine eigen_induction hA x ?_ ?_
  · intro v μ hv
    have hv' : B (T v) = μ • T v := by rw [h, hv, map_smul]
    rw [spectralProjection_eigen hB hv', spectralProjection_eigen hA hv]
    split
    · rfl
    · rw [map_zero]
  · intro v w hv hw
    rw [map_add, map_add, map_add, map_add, hv, hw]

lemma spectralProjection_comm (hA : A.IsSymmetric) (s : Set ℝ) (x : V) :
    A (spectralProjection A s x) = spectralProjection A s (A x) :=
  (spectralProjection_map hA hA A (fun _ => rfl) s x).symm

/-- Reduce an additive property within a spectral subspace to eigenvectors. -/
@[elab_as_elim]
lemma spectralProjection_induction (hA : A.IsSymmetric) {motive : V → Prop} {x : V}
    (hx : spectralProjection A s x = x)
    (zero : motive 0)
    (eig : ∀ v, ∀ μ ∈ s, A v = μ • v → motive v)
    (add : ∀ v w, motive v → motive w → motive (v + w)) : motive x := by
  rw [← hx]
  refine eigen_induction hA x ?_ ?_
  · intro v μ hv
    by_cases h : μ ∈ s
    · rw [spectralProjection_yes hA hv h]
      exact eig v μ h hv
    · rw [spectralProjection_no hA hv h]
      exact zero
  · intro v w hv hw
    rw [map_add]
    exact add _ _ hv hw

end

end Yamabe.TorusCap

end

end OAI
