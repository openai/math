module

public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Small conjugates

A compact-range matrix representation over a normed field can be
conjugated so all entries are universally bounded by one.
Just maximize a determinant.

Also a finite-range variant for arbitrary absolute value.
In the nonarchimedean case this gives a basis of a stable lattice.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity

open Matrix

variable {M ι K : Type*} [Monoid M] [Fintype ι] [DecidableEq ι]

namespace Stable
variable [Field K]

private lemma replacement (A B : Matrix ι ι K) (i j : ι) :
    (A.updateCol i ((A*B).col j)).det = B i j * A.det := by
  have e : (A*B).col j = fun k => ∑ l, B.col j l • A k l :=
    funext fun _ => Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [e, det_updateCol_sum]; rfl

theorem compact [TopologicalSpace K] [IsTopologicalRing K]
    (ρ : M →* Matrix ι ι K) (h : IsCompact (Set.range ρ))
    (v : AbsoluteValue K ℝ) (hc : Continuous v) :
    ∃ u : (Matrix ι ι K)ˣ, ∀ m i j, v ((u⁻¹.val * ρ m * u.val) i j) ≤ 1 := by
  let s := ⋃ i, (fun A => A.col i) '' Set.range ρ
  let t := {A : Matrix ι ι K | ∀ i, A.col i ∈ s}
  have hs : IsCompact s :=
    isCompact_iUnion (fun _ => h.image <| continuous_pi fun _ => continuous_id.matrix_elem _ _)
  have ht : IsCompact t := by
    have eq : t = (fun f : ι → ι → K => (Matrix.of f)ᵀ) '' {f | ∀ i, f i ∈ s} :=
      Set.Subset.antisymm (fun A ha => ⟨A.col, ha, rfl⟩) (by rintro _ ⟨f, hf, rfl⟩; exact hf)
    rw [eq]
    exact (isCompact_pi_infinite (fun _ => hs)).image <|
      continuous_matrix (fun i j => show Continuous (fun f : ι → ι → K => f j i) from
        (continuous_apply i).comp (continuous_apply j))
  have one : 1 ∈ t := fun i => Set.mem_iUnion.mpr ⟨i, 1, ⟨1, map_one _⟩, rfl⟩
  obtain ⟨A, ha, hmax⟩ := ht.exists_isMaxOn ⟨1, one⟩
    (hc.comp continuous_id.matrix_det).continuousOn
  have pos : 0 < v A.det := zero_lt_one.trans_le (by simpa using hmax one)
  obtain ⟨u, rfl⟩ : IsUnit A :=
    (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (fun e => by simp [e] at pos))
  refine ⟨u, fun m i j => ?_⟩
  apply le_of_mul_le_mul_right _ pos
  rw [one_mul, ← map_mul, ← replacement, mul_assoc u⁻¹.val,
    ← mul_assoc u.val, Units.mul_inv, one_mul]
  refine hmax (show u.val.updateCol i ((ρ m * u.val).col j) ∈ t from ?_)
  intro k
  obtain rfl | ne := eq_or_ne k i
  · have e : ∀ c, (u.val.updateCol k c).col k = c :=
      fun c => funext fun _ => updateCol_self
    rw [e]
    obtain ⟨l, _, ⟨n, rfl⟩, he⟩ := Set.mem_iUnion.mp (ha j)
    refine Set.mem_iUnion.mpr ⟨l, _, ⟨m*n, rfl⟩, ?_⟩
    rw [map_mul]
    exact congrArg ((ρ m) *ᵥ ·) he
  · have e : ∀ c, (u.val.updateCol i c).col k = u.val.col k :=
      fun _ => funext fun _ => updateCol_ne ne
    rw [e]
    exact ha k

theorem finite (ρ : M →* Matrix ι ι K) (h : (Set.range ρ).Finite)
    (v : AbsoluteValue K ℝ) :
    ∃ u : (Matrix ι ι K)ˣ, ∀ m i j, v ((u⁻¹.val * ρ m * u.val) i j) ≤ 1 :=
  letI : TopologicalSpace K := ⊥
  letI : DiscreteTopology K := ⟨rfl⟩
  compact ρ h.isCompact v continuous_of_discreteTopology

end Stable

theorem exists_small_conjugate [NormedField K]
    (ρ : M →* Matrix ι ι K) (h : IsCompact (Set.range ρ)) :
    ∃ u : (Matrix ι ι K)ˣ, ∀ m i j, ‖(u⁻¹.val * ρ m * u.val) i j‖ ≤ 1 :=
  Stable.compact ρ h (NormedField.toAbsoluteValue _) continuous_norm

end OAI.NumberTheory.Transcendence.Modularity
