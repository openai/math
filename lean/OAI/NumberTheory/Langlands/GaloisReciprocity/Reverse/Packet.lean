module

public import OAI.NumberTheory.Langlands.FRep.Defs

/-!
# Character expansion packet for reverse traces

Definitions, trace pairing on matrix blocks.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse

open FRep Module

variable {K G I : Type} [Field K] [Group G]
open scoped MonoidAlgebra

/-- Block diagonal algebra for a family of representations. -/
abbrev Blocks (V : I → FRep K G) := ∀ i, End K (V i)

/-- Group algebra action on the family. -/
def act (V : I → FRep K G) : K[G] →ₐ[K] Blocks V :=
  AlgHom.pi fun i => (V i).ρ.asAlgebraHom

variable [Fintype I]

/-- Weighted trace. -/
def wtrace (V : I → FRep K G) (u : I → K) : Blocks V →ₗ[K] K :=
  ∑ i, u i • (LinearMap.trace K (V i) ∘ₗ LinearMap.proj i)

/-- The conclusions over one field. -/
structure Packet [TopologicalSpace K] [TopologicalSpace G]
    (f : G → K) (r : ℕ) (V : I → FRep K G) (u : I → K) : Prop where
  cont : ∀ i, (V i).IsContinuous
  simple : ∀ i, (V i).Simple
  distinct : Pairwise fun i j => ¬(V i).Iso (V j)
  nz : ∀ i, u i ≠ 0
  expansion : ∀ g, f g = ∑ i, u i * (V i).char g
  dimension : r = ∑ i, (V i).dim ^ 2
  image : Function.Surjective (act V)
  nondeg : ∀ X, (∀ Y, wtrace V u (Y * X) = 0) → X = 0

variable {V : I → FRep K G} {u : I → K}

theorem wtrace_apply (X : Blocks V) :
    wtrace V u X = ∑ i, u i * LinearMap.trace K (V i) (X i) := by
  rw [wtrace, LinearMap.sum_apply]
  rfl

theorem wtrace_symm (X Y : Blocks V) :
    wtrace V u (X * Y) = wtrace V u (Y * X) := by
  simp_rw [wtrace_apply, Pi.mul_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg _ (LinearMap.trace_mul_comm _ _ _)

private theorem test [DecidableEq I] (X : Blocks V) (i : I) (y : End K (V i)) :
    wtrace V u ((Pi.single i y : Blocks V) * X) =
      u i * LinearMap.trace K (V i) (y * X i) := by
  rw [wtrace_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [ne]
  · simp

theorem nondegenerate (nz : ∀ i, u i ≠ 0) (X : Blocks V)
    (h : ∀ Y, wtrace V u (Y * X) = 0) : X = 0 := by
  classical
  funext i
  refine LinearMap.ext fun v => ?_
  by_contra hn
  obtain ⟨l, hl⟩ := Projective.exists_dual_eq_one K hn
  have t := h (Pi.single i (l.smulRight v))
  rw [test] at t
  change u i * LinearMap.trace K (V i) ((l ∘ₗ X i).smulRight v) = 0 at t
  rw [LinearMap.trace_smulRight, LinearMap.comp_apply, hl, mul_one] at t
  exact nz i t

theorem weights_nonzero (hne : ∀ i, Nontrivial (V i))
    (h : ∀ X, (∀ Y, wtrace V u (Y * X) = 0) → X = 0)
    (i : I) : u i ≠ 0 := by
  classical
  have := hne i
  intro z
  have e : (Pi.single i 1 : Blocks V) = 0 := h _ (fun Y => by
    rw [wtrace_symm, test, z, zero_mul])
  have : (1 : End K (V i)) = 0 := by simpa using congrFun e i
  exact one_ne_zero this

private theorem proportional {W : Type} [AddCommGroup W] [Module K W] [Nontrivial W]
    [FiniteDimensional K W] (l : End K W →ₗ[K] K)
    (s : ∀ x y, l (x * y) = l (y * x)) :
    ∃ u, ∀ x, l x = u * LinearMap.trace K W x := by
  obtain ⟨w, nw⟩ := exists_ne (0 : W)
  obtain ⟨f, fw⟩ := Projective.exists_dual_eq_one K nw
  let u := l (f.smulRight w)
  have rank1 (v) (g : Dual K W) :
      l (g.smulRight v) = u * LinearMap.trace K W (g.smulRight v) := by
    have a : f.smulRight v * g.smulRight w = g.smulRight v :=
      LinearMap.ext fun x => by simp [fw]
    have b : g.smulRight w * f.smulRight v = g v • f.smulRight w :=
      LinearMap.ext fun x => by simp [smul_smul, mul_comm]
    rw [LinearMap.trace_smulRight, ← a, s, b, map_smul, smul_eq_mul, mul_comm]
  refine ⟨u, fun x => ?_⟩
  let b := finBasis K W
  have e : (∑ i, (b.coord i ∘ₗ x).smulRight (b i)) = x :=
    LinearMap.ext fun v => by
      rw [LinearMap.sum_apply]
      exact b.sum_repr (x v)
  rw [← e, map_sum, map_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => rank1 ..

theorem weights (hne : ∀ i, Nontrivial (V i))
    (l : Blocks V →ₗ[K] K) (s : ∀ X Y, l (X * Y) = l (Y * X)) :
    ∃ u, l = wtrace V u := by
  classical
  have a (i) : ∃ u, ∀ x, l (Pi.single i x) = u * LinearMap.trace K (V i) x := by
    have := hne i
    refine proportional (l ∘ₗ LinearMap.single K (fun j => End K (V j)) i) (fun x y => ?_)
    change l (Pi.single i _) = l (Pi.single i _)
    rw [Pi.single_mul, Pi.single_mul, s]
  choose u hu using a
  refine ⟨u, LinearMap.ext fun X => ?_⟩
  conv => lhs; rw [← Finset.univ_sum_single X, map_sum]
  exact (Finset.sum_congr rfl fun i _ => hu i _).trans (wtrace_apply X).symm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse
