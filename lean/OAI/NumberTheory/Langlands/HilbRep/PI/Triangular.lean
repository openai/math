module

public import OAI.NumberTheory.Langlands.HilbRep.PI.Transfer
public import Mathlib.Data.Matrix.Mul
import OAI.NumberTheory.Langlands.HilbRep.PI.Stone
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Density from faithful triangular modules

Assume a faithful finite-dimensional continuous representation, respecting
some adjoint and triangular on B, where G = B K. Kronecker products
(and conjugation) preserve these features (except faithfulness).
Coefficients are dense by Stone–Weierstrass and are of the required
highest-weight kind: on an irreducible summand, choose a maximal nonzero
coordinate to find a B eigenfunctional.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open Matrix
open scoped Kronecker

variable {G : Type} [Group G] [TopologicalSpace G]

structure Triangular (B : Set G) (adj : G → G) where
  I : Type
  [fin : Fintype I]
  [po : PartialOrder I]
  [dec : DecidableEq I]
  r : G →* Matrix I I ℂ
  cont (i j) : Continuous fun g => r g i j
  star_apply (g i j) : r (adj g) i j = star (r g j i)
  upper {g i j} : g ∈ B → r g i j ≠ 0 → i ≤ j

namespace Triangular

attribute [instance] fin po dec

variable {B : Set G} {adj : G → G} (T : Triangular B adj)

private abbrev rep : HilbRep G where
  V := EuclideanSpace ℂ T.I
  ρ := (toEuclideanCLM (𝕜 := ℂ) (n := T.I)).toMonoidHom.comp T.r
  continuous_ρ x :=
    (PiLp.continuous_toLp _ _).comp (continuous_pi (fun i => continuous_finsetSum Finset.univ
      (fun j _ => (T.cont i j).mul (continuous_const (y := x j)))))

private theorem highest (K : Subgroup G) (h : ∀ g, ∃ b ∈ B, ∃ k : K, g = b * k) :
    Highest T.rep K where
  fd := show FiniteDimensional ℂ (EuclideanSpace ℂ T.I) from inferInstance
  adj g := by
    refine ⟨adj g, fun x y => ?_⟩
    have he : T.r (adj g) = star (T.r g) := Matrix.ext (T.star_apply g)
    change _ = inner ℂ ((toEuclideanCLM (𝕜 := ℂ) (n := T.I)) (T.r (adj g)) x) y
    rw [he,map_star]
    exact (ContinuousLinearMap.adjoint_inner_left ..).symm
  detect A hi := by
    have := hi.nontrivial
    let f (i : T.I) : A.rep →L[ℂ] ℂ :=
      PiLp.proj _ _ i ∘L A.emb.toContinuousLinearMap
    have hn : {i | f i ≠ 0}.Nonempty := by
      obtain ⟨x,hx⟩ := exists_ne (0 : A.rep)
      by_contra! hz
      apply hx
      apply A.emb.injective
      rw [map_zero]
      apply PiLp.ext
      intro i
      have hi : f i = 0 := by
        by_contra h
        have : i ∈ {i | f i ≠ 0} := h
        simp [hz] at this
      exact DFunLike.congr_fun hi x
    obtain ⟨i,hi,hm⟩ := (Set.toFinite _).exists_maximal hn
    refine ⟨f i,hi,fun g => ?_⟩
    obtain ⟨b,hb,k,rfl⟩ := h g
    refine ⟨k,T.r b i i,fun x => ?_⟩
    rw [A.rep.ρ_mul]
    let y := A.rep.ρ k x
    change ∑ j, T.r b i j * f j y = _
    refine Finset.sum_eq_single_of_mem i (Finset.mem_univ _) ?_
    intro j _ hne
    by_contra hn
    obtain ⟨ha,hb'⟩ := mul_ne_zero_iff.mp hn
    have hij := T.upper hb ha
    have hj : f j ≠ 0 := fun e => hb' (DFunLike.congr_fun e _)
    exact hne (hij.antisymm (hm hj hij)).symm

private def trivialRep (B : Set G) (adj : G → G) : Triangular B adj where
  I := Fin 1
  r := 1
  cont _ _ := continuous_const
  star_apply g i j := by rw [Subsingleton.elim i j]; simp
  upper _ _ := (Subsingleton.elim ..).le

private def conj : Triangular B adj where
  I := T.I
  r := (starRingEnd ℂ).mapMatrix.toMonoidHom.comp T.r
  cont i j := (T.cont i j).star
  star_apply g i j := congrArg star (T.star_apply g i j)
  upper hb hn := T.upper hb (fun h => hn ((congrArg star h).trans (star_zero _)))

private def tensor (R : Triangular B adj) : Triangular B adj where
  I := T.I × R.I
  r := {
    toFun := fun g => T.r g ⊗ₖ R.r g
    map_one' := by rw [map_one,map_one,one_kronecker_one]
    map_mul' := by intros; rw [map_mul,map_mul,mul_kronecker_mul] }
  cont i j := (T.cont i.1 j.1).mul (R.cont i.2 j.2)
  star_apply g i j := by
    change T.r (adj g) i.1 j.1 * R.r (adj g) i.2 j.2 =
      star (T.r g j.1 i.1 * R.r g j.2 i.2)
    rw [star_apply,star_apply,star_mul,mul_comm]
  upper {g i j} hb hn := by
    change T.r g i.1 j.1 * R.r g i.2 j.2 ≠ 0 at hn
    obtain ⟨ht,hr⟩ := mul_ne_zero_iff.mp hn
    exact ⟨T.upper hb ht,R.upper hb hr⟩

private def coeff (i j : T.I) : C(G,ℂ) := ⟨_,T.cont i j⟩

theorem rich (K : Subgroup G) (h : ∀ g, ∃ b ∈ B, ∃ k : K, g = b * k)
    (hf : Function.Injective T.r) : Rich K := by
  let S : Set C(G,ℂ) := {f | ∃ (R : Triangular B adj) (i j : R.I), f = R.coeff i j}
  have hs : S ⊆ polyCoeff K := by
    rintro _ ⟨R,i,j,rfl⟩
    refine ⟨R.rep,PiLp.proj _ _ i,WithLp.toLp 2 (Pi.single j 1),
      R.highest K h,fun g => ?_⟩
    change R.r g i j = ((R.r g) *ᵥ Pi.single j 1) i
    simp
  refine (dense_span S ?_ ?_ ?_ ?_).mono (Submodule.span_mono hs)
  · refine ⟨trivialRep B adj,(0 : Fin 1),(0 : Fin 1),ContinuousMap.ext fun _ => ?_⟩
    exact (Matrix.one_apply_eq _).symm
  · rintro _ ⟨R,i,j,rfl⟩ _ ⟨P,k,l,rfl⟩
    exact ⟨R.tensor P,(i,k),(j,l),rfl⟩
  · rintro _ ⟨R,i,j,rfl⟩
    exact ⟨R.conj,i,j,rfl⟩
  · intro x y h
    by_contra! hn
    exact h (hf (Matrix.ext fun i j => hn (T.coeff i j) ⟨T,i,j,rfl⟩))

end Triangular
end OAI.NumberTheory.Langlands.HilbRep.PI
