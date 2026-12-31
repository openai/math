module

public import OAI.NumberTheory.Langlands.URep.Class.Invariants

import OAI.NumberTheory.Langlands.UOpsRoots
import OAI.NumberTheory.Langlands.UOpsCharacter
import OAI.NumberTheory.Langlands.URep.Pullback
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.UOpsOps

/-! Unitary elements have the conjugacy class specified by their root multiset. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.URep.Class

variable {G : Type*} [Group G] [TopologicalSpace G] {n : ℕ}

open Matrix

open scoped ComplexConjugate

private lemma diag_unitary (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    diagonal a ∈ _root_.unitary (Matrix (Fin n) (Fin n) ℂ) := by
  have e : star (diagonal a) = diagonal (fun i ↦ conj (a i)) := by
    ext i j
    by_cases h : i = j <;> simp [h, Ne.symm]
  constructor <;> rw [e, diagonal_mul_diagonal, ← diagonal_one] <;>
    simp [Complex.mul_conj', Complex.conj_mul', ha]

private def diagRep (a : Fin n → ℂ) (ha : ∀ i, ‖a i‖ = 1) :
    URep (Multiplicative ℤ) where
  dim := n
  ρ := {
    toFun := fun z ↦ diagonal (fun i ↦ a i ^ z.toAdd)
    map_one' := by simp
    map_mul' z z' := by
      rw [diagonal_mul_diagonal]
      refine congrArg diagonal (funext fun i ↦ zpow_add₀ ?_ _ _)
      exact norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero) }
  continuous_ρ := continuous_of_discreteTopology
  unitary z := diag_unitary _ (by simp [ha])

theorem diagonalizes (x : Class G) (g : G) (a : Fin n → ℂ)
    (h : x.roots g = Finset.univ.val.map a) :
    ∃ e : x.Space ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n), ∀ v,
      e (x.act g v) = toEuclideanLin (diagonal a) (e v) := by
  have ha (i : Fin n) : ‖a i‖ = 1 :=
    x.norm_root (g := g) (by rw [h]; exact Multiset.mem_map.mpr ⟨i,by simp,rfl⟩)
  let p : Multiplicative ℤ →ₜ* G := ⟨zpowersHom G g,continuous_of_discreteTopology⟩
  have cl : (x.urep.comp p).cl = (diagRep a ha).cl := by
    apply char_injective
    rw [char_cl, char_cl]
    funext z
    rw [URep.char_comp]
    change x.char (g ^ z.toAdd) = (diagonal (fun i ↦ a i ^ z.toAdd)).trace
    rw [← sum_roots, ← roots_rep, FRep.roots_zpow, roots_rep, h, Multiset.map_map,
      trace_diagonal]
    rfl
  obtain ⟨e⟩ := URep.cl_eq_iff.mp cl
  refine ⟨e.toLinearEquiv, fun v ↦ ?_⟩
  have t := e.isIntertwining _ _ (Multiplicative.ofAdd 1) v
  change e.toLinearEquiv (x.act (g ^ (1:ℤ)) v) =
    toEuclideanLin (diagonal (fun i ↦ a i ^ (1:ℤ))) (e.toLinearEquiv v) at t
  simp only [zpow_one] at t
  exact t

theorem det_rep (x : Class G) : x.rep.det = x.det :=
  x.rep_iso.det

end OAI.NumberTheory.Langlands.URep.Class
