module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.SummitCore
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Supply
public import OAI.NumberTheory.Langlands.Extensions.Multiset.RootsBasic
import OAI.NumberTheory.Langlands.Linear
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Powers of a unitary representation
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit

open ArithmeticGeometry.Langlands Extensions
open Polynomial Matrix

variable {n : Type} [DecidableEq n] [Fintype n] (A B : Matrix n n ℂ)

lemma powerSum_matrix (j : ℕ) : A.charpoly.roots.powerSum j = trace (A ^ j) := by
  rw [trace_eq_sum_roots_charpoly, ← charpoly_toLin', ← charpoly_toLin' (A ^ j),
    toLin'_pow, LinearMap.roots_charpoly_pow _ (IsAlgClosed.splits _)]
  rfl

lemma roots_smul (c : ℂ) : (c • A).charpoly.roots = A.charpoly.roots.map (c * ·) := by
  rw [← charpoly_toLin', ← charpoly_toLin' A, map_smul,
    LinearMap.roots_charpoly_smul _ (IsAlgClosed.splits _)]

lemma roots_inverse (h : A * B = 1) : B.charpoly.roots = A.charpoly.roots.map (·⁻¹) := by
  rw [← charpoly_toLin', ← charpoly_toLin' A]
  apply LinearMap.roots_charpoly_of_mul_eq_one _ (IsAlgClosed.splits _)
  exact (toLin'_mul ..).symm.trans (by rw [h]; exact toLin'_one)

lemma index (s : Multiset ℂ) :
    ∃ (d : ℕ) (α : Fin d → ℂ), (∀ j, s.powerSum j = ∑ i, α i ^ j) ∧
      ∀ z ∈ s, ∃ i, α i = z := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨0,0,by simp [Multiset.zero_powerSum]⟩
  | cons x s ih =>
    obtain ⟨d,α,h,m⟩ := ih
    refine ⟨d+1,Fin.cons x α,fun j => ?_,fun z hz => ?_⟩
    · simp [Multiset.cons_powerSum,h,Fin.sum_univ_succ]
    · rcases Multiset.mem_cons.mp hz with rfl|h
      · exact ⟨0,rfl⟩
      obtain ⟨i,rfl⟩ := m z h
      exact ⟨i.succ,by simp⟩

variable {K : Type} [Group K] [TopologicalSpace K] {M : Mission}
  {τ : URep K} {h : Nat.Primes → K}
  (ht : M.Traces τ h) {p : Nat.Primes} (hp : M.good p)

def matrix (M : Mission) (τ : URep K) (p : Nat.Primes) (g : K) :
    Matrix (Fin τ.dim) (Fin τ.dim) ℂ :=
  (p.val : ℂ)^M.d • τ.ρ g

include ht hp

lemma value_char (g : K) (e : g = h p ∨ g = (h p)⁻¹)
    (j : ℕ) (hj : 0 < j) : (M.trace p j : ℂ) = τ.char (g ^ j) := by
  rcases e with rfl|rfl
  · exact ht p hp j hj
  rw [inv_pow, URep.char, τ.ρ_inv, trace_conjTranspose, ← URep.char,
    ← ht p hp j hj]; simp

lemma value_eq (g : K) (e : g = h p ∨ g = (h p)⁻¹)
    (j : ℕ) (hj : 0 < j) :
    (M.value M.d p j : ℂ) = (matrix M τ p g).charpoly.roots.powerSum j := by
  rw [value_factor,Mission.scalar,ite_eq_left hp,matrix,roots_smul,Multiset.powerSum_map_mul,
    powerSum_matrix,← map_pow,← URep.char,← value_char ht hp g e j hj]
  push_cast; rfl

omit hp in
lemma psum : Pack.PowerSum (M.value M.d) := by
  intro p
  by_cases hp : M.good p
  · obtain ⟨d,α,r,_⟩ := index (matrix M τ p (h p)).charpoly.roots
    refine ⟨ℂ,inferInstance,algebraMap ℝ ℂ,d,α,1,fun j hj => ?_⟩
    rw [Rat.cast_one,one_mul,← r]
    exact value_eq ht hp _ (Or.inl rfl) j hj
  · refine ⟨ℝ,inferInstance,RingHom.id _,0,0,0,fun j _ => ?_⟩
    simp [value_factor,Mission.scalar,hp]

lemma roots_integral (r : Pack.RootsIntegral (M.value M.d))
    (g : K) (e : g = h p ∨ g = (h p)⁻¹) :
    ∀ z ∈ (matrix M τ p g).charpoly.roots, IsIntegral ℤ z := by
  intro z hz
  obtain ⟨d,α,h,m⟩ := index (matrix M τ p g).charpoly.roots
  obtain ⟨i,rfl⟩ := m z hz
  exact r p (algebraMap ℝ ℂ) α (fun j hj => (value_eq ht hp g e j hj).trans (h _)) i

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Summit
