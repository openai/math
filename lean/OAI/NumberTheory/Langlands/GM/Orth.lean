module

public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Projection
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Analysis.Complex.Basic

/-!
# Orthogonal projections on coordinate spaces.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open Matrix Module

class DotDefinite (k : Type) [Field k] [StarRing k] : Prop where
  definite : ∀ {J : Type} [Fintype J] (x : J → k), star x ⬝ᵥ x = 0 → x = 0

instance : DotDefinite ℚ := ⟨fun _ => dotProduct_self_eq_zero.mp⟩
open scoped ComplexOrder in
instance : DotDefinite ℂ := ⟨fun _ => dotProduct_star_self_eq_zero.mp⟩

variable {k J : Type} [Field k] [StarRing k] [Fintype J] (U : Submodule k (J → k))

def ort (U : Submodule k (J → k)) : Submodule k (J → k) where
  carrier := {x | ∀ y ∈ U, star y ⬝ᵥ x = 0}
  zero_mem' _ _ := dotProduct_zero _
  add_mem' ha hb y hy := by rw [dotProduct_add, ha y hy, hb y hy, add_zero]
  smul_mem' c _ ha y hy := by rw [dotProduct_smul, ha y hy, smul_zero]

lemma mem_ort {x} : x ∈ ort U ↔ ∀ y ∈ U, star y ⬝ᵥ x = 0 := Iff.rfl

lemma adj_pair (M : Matrix J J k) (x y : J → k) :
    star y ⬝ᵥ (M *ᵥ x) = star (Mᴴ *ᵥ y) ⬝ᵥ x := by
  rw [dotProduct_mulVec, star_mulVec, conjTranspose_conjTranspose]


lemma mulVec_mem_ort {M : Matrix J J k} (h : ∀ y ∈ U, Mᴴ *ᵥ y ∈ U)
    {x : J → k} (hx : x ∈ ort U) : M *ᵥ x ∈ ort U :=
  fun y hy => by rw [adj_pair]; exact hx _ (h y hy)

variable [DotDefinite k]

lemma ort_isCompl : IsCompl U (ort U) := by
  have hd : Disjoint U (ort U) := Submodule.disjoint_def.mpr fun x hx ho =>
    DotDefinite.definite _ (ho x hx)
  refine ⟨hd, codisjoint_iff.mpr (Submodule.eq_top_of_disjoint _ _ ?_ hd)⟩
  let b := finBasis k U
  let L : (J → k) →ₗ[k] (Fin (finrank k U) → k) :=
    { toFun := fun x i => star (b i).val ⬝ᵥ x
      map_add' := fun _ _ => funext fun _ => dotProduct_add ..
      map_smul' := fun _ _ => funext fun _ => dotProduct_smul .. }
  have h : LinearMap.ker L ≤ ort U := by
    intro x hx
    suffices ∀ y : U, star y.val ⬝ᵥ x = 0 from fun z hz => this ⟨z,hz⟩
    intro y
    have hm : y ∈ Submodule.span k (Set.range b) := by rw [b.span_eq]; trivial
    induction hm using Submodule.span_induction with
    | mem _ hz =>
      obtain ⟨i,rfl⟩ := hz
      exact congrFun (LinearMap.mem_ker.mp hx) i
    | zero => simp
    | add _ _ _ _ h g => rw [Submodule.coe_add, star_add, add_dotProduct, h, g, add_zero]
    | smul _ _ _ h => rw [Submodule.coe_smul_of_tower, star_smul, smul_dotProduct, h, smul_zero]
  rw [← L.finrank_range_add_finrank_ker]
  exact Nat.add_le_add (by simpa using (LinearMap.range L).finrank_le) (Submodule.finrank_mono h)

variable [DecidableEq J]

def ortProj : Matrix J J k :=
  LinearMap.toMatrix' (U.projection _ (ort_isCompl U))

lemma ortProj_mem (x) : ortProj U *ᵥ x ∈ U := by
  rw [ortProj, LinearMap.toMatrix'_mulVec]
  exact Submodule.projection_apply_mem ..

lemma ortProj_fix {x} (hx : x ∈ U) : ortProj U *ᵥ x = x := by
  rw [ortProj, LinearMap.toMatrix'_mulVec]
  exact Submodule.projection_apply_of_mem_left _ hx

lemma ortProj_zero {x} : ortProj U *ᵥ x = 0 ↔ x ∈ ort U := by
  rw [ortProj, LinearMap.toMatrix'_mulVec, Submodule.projection_apply_eq_zero_iff]

lemma sub_ortProj (x) : x - ortProj U *ᵥ x ∈ ort U := by
  rw [← ortProj_zero, mulVec_sub, ortProj_fix U (ortProj_mem U x), sub_self]

lemma comm_ortProj {M : Matrix J J k}
    (h : ∀ x ∈ U, M *ᵥ x ∈ U) (h' : ∀ x ∈ U, Mᴴ *ᵥ x ∈ U) : Commute M (ortProj U) := by
  have hh (x) : ortProj U *ᵥ (M *ᵥ x) = M *ᵥ (ortProj U *ᵥ x) := by
    have hp := mulVec_mem_ort U h' (sub_ortProj U x)
    rwa [← ortProj_zero, mulVec_sub, mulVec_sub,
      ortProj_fix U (h _ (ortProj_mem U x)), sub_eq_zero] at hp
  exact ext_of_mulVec_single fun i => by rw [← mulVec_mulVec, ← mulVec_mulVec, hh]

lemma ortProj_adjoint : (ortProj U)ᴴ = ortProj U := by
  apply ext_of_mulVec_single
  suffices ∀ x y, star y ⬝ᵥ ((ortProj U)ᴴ *ᵥ x) = star y ⬝ᵥ (ortProj U *ᵥ x) by
    intro i
    ext j
    simpa using this (Pi.single i 1) (Pi.single j 1)
  intro x y
  rw [adj_pair, conjTranspose_conjTranspose]
  have h := sub_ortProj U x _ (ortProj_mem U y)
  have h' := congrArg star (sub_ortProj U y _ (ortProj_mem U x))
  rw [dotProduct_sub, sub_eq_zero] at h
  rw [star_dotProduct, star_star, star_sub, sub_dotProduct, star_zero, sub_eq_zero] at h'
  exact h.trans h'.symm
