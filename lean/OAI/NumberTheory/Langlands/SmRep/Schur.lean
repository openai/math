module

public import OAI.NumberTheory.Langlands.SmRep.Irred
public import OAI.NumberTheory.Langlands.SmRep.Fixed
import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Schur's lemma

Over ℂ on an at most countable-dimensional space an endomorphism cannot have
empty algebraic spectrum. Indeed, suppose `(T - λ)y λ = x` for all λ and a
nonzero x. If x is not in the span of the y λ, postcompose T with the projection
killing x and fixing this span; this makes the y λ eigenvectors, contradicting
the dimension bound. So x lies in the span of finitely many y λ, which then
gives a nonzero T-stable finite-dimensional subspace.
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {π σ : SmRep G}

def ScalarEnd (π : SmRep G) : Prop :=
  ∀ f : π.Hom π, ∃ z : ℂ, f = z • Hom.id π

lemma ScalarEnd.apply (h : π.ScalarEnd) (f : π.Hom π) :
    ∃ z : ℂ, ∀ x, f x = z • x := by
  obtain ⟨z,rfl⟩ := h f; exact ⟨z,fun _ => rfl⟩

open TopologicalSpace

lemma countable_orbit [IsTopologicalGroup G] [SeparableSpace G] (π : SmRep G) (x : π) :
    (Set.range fun g => π.ρ g x).Countable := by
  obtain ⟨S,hS,hd⟩ := exists_countable_dense G
  apply (hS.image (fun g => π.ρ g x)).mono
  rintro _ ⟨g,rfl⟩
  obtain ⟨t,ht,he⟩ := hd.inter_nhds_nonempty ((π.locallyConstant_ρ x).eventually_eq g)
  exact ⟨t,ht,he⟩

lemma Irred.rank_le_aleph0 [IsTopologicalGroup G] [SeparableSpace G] (h : π.Irred) :
    Module.rank ℂ π ≤ Cardinal.aleph0 := by
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  have le := rank_span_le (R := ℂ) (Set.range fun g => π.ρ g x)
  rw [← π.toSubmodule_span_singleton, h.span hx, Sub.toSubmodule_top, rank_top] at le
  have := (π.countable_orbit x).to_subtype
  exact le.trans Cardinal.mk_le_aleph0

private lemma span_resolvent (hr : Module.rank ℂ π ≤ Cardinal.aleph0)
    (T : Module.End ℂ π) (x : π) (hx : x ≠ 0) (y : ℂ → π)
    (hy : ∀ z, T (y z) = x + z • y z) :
    x ∈ Submodule.span ℂ (Set.range y) := by
  by_contra h
  obtain ⟨l,hl,hly⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h inferInstance
  have hy0 z : l (y z) = 0 := by
    apply (Submodule.mem_bot ℂ).mp
    rw [← hly]
    exact ⟨_,Submodule.subset_span (Set.mem_range_self z),rfl⟩
  let P : Module.End ℂ π := LinearMap.id - l.smulRight ((l x)⁻¹ • x)
  have px : P x = 0 := by simp [P, smul_smul, hl]
  have py z : P (y z) = y z := by simp [P, hy0]
  have li : LinearIndependent ℂ y := by
    refine (show Module.End ℂ π from P.comp T).eigenvectors_linearIndependent' id Function.injective_id y (fun z => ⟨?_,?_⟩)
    · rw [Module.End.mem_eigenspace_iff, LinearMap.comp_apply, hy, map_add, px, map_smul,
        py, zero_add]
      rfl
    · intro hz
      exact hx (by simpa [hz] using (hy z).symm)
  have lt : Cardinal.aleph0 < Cardinal.mk ℂ := by
    rw [Cardinal.mk_complex]; exact Cardinal.aleph0_lt_continuum
  exact lt.not_ge (li.cardinal_le_rank.trans hr)

namespace Irred

variable (h : π.Irred)
include h

lemma scalar_of_finite (f : π.Hom π) (S : Submodule ℂ π) [FiniteDimensional ℂ S]
    (hn : Nontrivial S) (hf : ∀ x ∈ S, f x ∈ S) : ∃ z : ℂ, f = z • Hom.id π := by
  let T : Module.End ℂ S := f.toLinearMap.restrict hf
  obtain ⟨z,hz⟩ := T.exists_eigenvalue
  obtain ⟨v,hv,hv'⟩ := hz.exists_hasEigenvector
  rw [Module.End.mem_eigenspace_iff] at hv
  have he : f v = z • (v : π) := congrArg Subtype.val hv
  refine ⟨z, sub_eq_zero.mp ?_⟩
  by_contra ne
  exact hv' (Subtype.ext (h.injective ne (by simp [he])))

lemma scalarEnd_of_admissible [IsTopologicalGroup G] (ha : π.Admissible) :
    π.ScalarEnd := by
  intro f
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  have := ha _ (π.isOpen_stabilizer x)
  refine h.scalar_of_finite f (π.fixed (π.stabilizer x)) ?_ (fun _ => f.mem_fixed)
  exact ⟨⟨x,fun _ hk => hk⟩,0,fun e => hx (congrArg Subtype.val e)⟩

lemma scalarEnd_of_rank_le (hr : Module.rank ℂ π ≤ Cardinal.aleph0) : π.ScalarEnd := by
  intro f
  have := h.nontrivial
  obtain ⟨x,hx⟩ := exists_ne (0 : π)
  by_contra hn
  push Not at hn
  choose y hy using fun z => h.surjective (sub_ne_zero.mpr (hn z)) x
  have e (z : ℂ) : f (y z) = x + z • y z := sub_eq_iff_eq_add.mp (hy z)
  obtain ⟨S,hS,xS⟩ := Submodule.mem_span_finite_of_mem_span
    (span_resolvent hr f.toLinearMap x hx y e)
  have := FiniteDimensional.span_of_finite (K := ℂ) S.finite_toSet
  have hsc := h.scalar_of_finite f (Submodule.span ℂ (S : Set π))
    ⟨⟨x,xS⟩,0,fun h => hx (congrArg Subtype.val h)⟩
  have hf : Submodule.span ℂ (S : Set π) ≤
      Submodule.comap f.toLinearMap (Submodule.span ℂ (S : Set π)) := by
    rw [Submodule.span_le]
    intro u hu
    obtain ⟨z,rfl⟩ := hS hu
    change f (y z) ∈ Submodule.span ℂ (S : Set π)
    rw [e]
    exact Submodule.add_mem _ xS (Submodule.smul_mem _ _ (Submodule.subset_span hu))
  obtain ⟨z,hz⟩ := hsc (fun _ hu => hf hu)
  exact hn z hz

lemma scalarEnd [IsTopologicalGroup G] [SeparableSpace G] : π.ScalarEnd :=
  h.scalarEnd_of_rank_le h.rank_le_aleph0

end Irred

namespace ScalarEnd

lemma smul_iso (h : π.ScalarEnd) (e : π.Iso σ) (f : π.Hom σ) :
    ∃ z : ℂ, f = z • e.toHom := by
  obtain ⟨z,hz⟩ := h.apply (e.symm.toHom.comp f)
  refine ⟨z,Hom.ext fun x => ?_⟩
  change f x = z • e x
  rw [← e.apply_symm_apply (f x), ← map_smul]
  exact congrArg e (hz x)

lemma smul_of_bijective (h : π.ScalarEnd) {g : π.Hom σ} (hg : Function.Bijective g)
    (f : π.Hom σ) : ∃ z : ℂ, f = z • g :=
  h.smul_iso (g.ofBijective hg) f

lemma of_isIso (h : π.ScalarEnd) (e : π.IsIso σ) : σ.ScalarEnd := by
  obtain ⟨e⟩ := e
  intro f
  obtain ⟨z,hz⟩ := h.smul_iso e (f.comp e.toHom)
  refine ⟨z,Hom.ext fun x => ?_⟩
  obtain ⟨x,rfl⟩ := e.surjective x
  exact DFunLike.congr_fun hz x

lemma central (h : π.ScalarEnd) (g : G) (hg : ∀ k, g * k = k * g) :
    ∃ z : ℂ, ∀ x, π.ρ g x = z • x :=
  h.apply ⟨π.ρ g, fun k _ => by rw [← ρ_mul, hg, ρ_mul]⟩

end ScalarEnd

lemma Irred.exists_smul [IsTopologicalGroup G] [SeparableSpace G]
    (hp : π.Irred) (hs : σ.Irred) {g : π.Hom σ} (hg : g ≠ 0) (f : π.Hom σ) :
    ∃ z : ℂ, f = z • g :=
  hp.scalarEnd.smul_of_bijective (hp.bijective hs hg) f

end OAI.NumberTheory.Langlands.SmRep
