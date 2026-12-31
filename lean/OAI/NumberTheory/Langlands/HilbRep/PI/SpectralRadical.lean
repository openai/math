module

public import OAI.NumberTheory.Langlands.HilbRepDefs
public import OAI.NumberTheory.Langlands.SmRep.Constructions
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import OAI.NumberTheory.Langlands.SmRep.FG
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic

/-!
# Lifting annihilation from smooth irreducibles

Test an operator polynomial, selfadjoint and landing in a small-level
space, on smooth irreducible representations. If it vanishes always, its
spectrum is trivial. To see this, in the smooth part of B(H) for left
translation, view the operator itself as a test vector. Any putative
nonzero spectral value can be realized as eigenvalue on a quotient. But
it would descend further to a simple quotient of a cyclic module.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.HilbRep.PI

open Module Topology

variable {G : Type} [Group G] [TopologicalSpace G] {π : HilbRep G}
variable (G) in
abbrev Family := ∀ X : SmRep G, End ℂ X

structure Graph (A : π →L[ℂ] π) (B : Family G) : Prop where
  natural {X Y : SmRep G} (f : X.Hom Y) (x : X) : f (B X x) = B Y (f x)
  realize {X : SmRep G} (f : X →ₗ[ℂ] π) (hf : ∀ g x, f (X.ρ g x) = π.ρ g (f x)) (x : X) :
    f (B X x) = A (f x)

variable {A : π →L[ℂ] π} {B : Family G}

private theorem eigen_zero (h : Graph A B) (hz : ∀ X : SmRep G, X.Irred → B X = 0)
    {c : ℂ} (hc : c ≠ 0) {X : SmRep G} {x : X}
    (he : c • x = B X x) : x = 0 := by
  by_contra hx
  obtain ⟨S,y,Y,p,-,hy,hi,-,hn⟩ := SmRep.exists_irred_quot_span hx
  have hm : c • y = B _ y := by
    apply S.ses.injective
    rw [map_smul, h.natural, hy, he]
  have hm := congrArg p hm
  rw [map_smul, h.natural, hz Y hi, LinearMap.zero_apply] at hm
  exact smul_ne_zero hc hn hm

private theorem radical (h : Graph A B) (hz : ∀ X : SmRep G, X.Irred → B X = 0)
    {c : ℂ} (hc : c ≠ 0) {X : SmRep G} (x : X) :
    x ∈ X.span {c • x - B X x} := by
  let S := X.span {c • x - B X x}
  have he := (S.proj_eq_zero _).mpr (X.mem_span_singleton _)
  rw [map_sub,map_smul,h.natural,sub_eq_zero] at he
  exact (S.proj_eq_zero _).mp (eigen_zero h hz hc he)

private theorem radical_ops [IsTopologicalGroup G]
    (h : Graph A B) (hz : ∀ X : SmRep G, X.Irred → B X = 0)
    {c : ℂ} (hc : c ≠ 0) (L : π →L[ℂ] π) (hs : ∀ᶠ g in 𝓝 1, π.ρ g * L = L) :
    ∃ T : π →L[ℂ] π, T * (c • L - A * L) = L := by
  let p : Representation ℂ G (π →L[ℂ] π) :=
    (Algebra.lmul ℂ _).toMonoidHom.comp π.ρ
  let X := SmRep.smoothPart p
  let f : X →ₗ[ℂ] _ := (SmRep.smoothVectors p).subtype
  have hf (g : G) (x : X) : f (X.ρ g x) = π.ρ g * f x := rfl
  let x : X := ⟨L,hs⟩
  have hr : f (B X x) = A * L := by
    apply ContinuousLinearMap.ext
    intro v
    exact h.realize (((ContinuousLinearMap.apply ℂ π) v).toLinearMap.comp f)
      (fun _ _ => rfl) x
  obtain ⟨_,_,z,g,he⟩ := SmRep.exists_sum_of_mem_span_singleton (radical h hz hc x)
  refine ⟨∑ i, z i • π.ρ (g i), ?_⟩
  have he := congrArg f he
  have heq : f (c • x - B X x) = c • L - A * L := by
    rw [map_sub,hr,map_smul]; rfl
  rw [Finset.sum_mul]
  rw [map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl (fun i _ => ?_)) he
  rw [smul_mul_assoc,map_smul,hf,heq]

private theorem unit_selfadj {R : Type*} [Ring R] [StarRing R] {a b : R}
    (ha : IsSelfAdjoint a) (he : b * a = 1) : IsUnit a := by
  have h : a * star b = 1 := by simpa [ha.star_eq] using congrArg star he
  have hb : b = star b := by
    calc
      b = b * (a * star b) := by rw [h,mul_one]
      _ = star b := by rw [← mul_assoc,he,one_mul]
  exact isUnit_iff_exists.mpr ⟨b,by rw [hb,h],he⟩

theorem Graph.zero [IsTopologicalGroup G]
    (h : Graph A B) (hz : ∀ X : SmRep G, X.Irred → B X = 0)
    (ha : IsSelfAdjoint A) (hs : ∀ᶠ g in 𝓝 1, π.ρ g * A = A) :
    A = 0 := by
  suffices h : spectrum ℝ A ⊆ {0} by
    simpa using CFC.eq_algebraMap_of_spectrum_subset_singleton A _ h ha
  intro c hm
  by_contra hc
  change c ≠ 0 at hc
  obtain ⟨T,hT⟩ := radical_ops h hz (Complex.ofReal_ne_zero.mpr hc) A hs
  apply spectrum.mem_iff.mp hm
  refine unit_selfadj (b := c⁻¹ • (1 + T * A)) (IsSelfAdjoint.sub ?_ ha) ?_
  · exact (IsSelfAdjoint.all _).algebraMap _
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, add_mul, one_mul, mul_assoc,
    mul_sub A, mul_smul_comm, mul_one]
  rw [Complex.coe_smul] at hT
  rw [hT,sub_add_cancel,inv_smul_smul₀ hc]

end OAI.NumberTheory.Langlands.HilbRep.PI
