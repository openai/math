module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Artinian.Module

/-!
# Interpolation of homogeneous polynomials

If samples over a ring are independent after specialization to a field,
then their vanishing equations over the field are spanned by vanishing
equations upstairs. Moreover, we can lift a Lagrange basis up to a common
denominator.
-/

public section
noncomputable section

namespace MvPolynomial

variable {ι R k I : Type*} [CommRing R] [Field k] {d : ℕ}

/-- Samples on which one can prescribe arbitrary values in degree `d`. -/
def FreeSamples (d : ℕ) (v : I → ι → k) : Prop :=
  ∀ i, ∃ p : MvPolynomial ι k, p.IsHomogeneous d ∧ p.eval (v i) ≠ 0 ∧
    ∀ j, j ≠ i → p.eval (v j) = 0

lemma exists_freeSamples [Finite ι] (d : ℕ) (v : I → ι → k) :
    ∃ S : Finset I, FreeSamples d (fun i : S => v i) ∧
      ∀ p : MvPolynomial ι k, p.IsHomogeneous d →
        (∀ i ∈ S, p.eval (v i) = 0) → ∀ i, p.eval (v i) = 0 := by
  classical
  let good (S : Finset I) := ∀ p : MvPolynomial ι k, p.IsHomogeneous d →
      (∀ i ∈ S, p.eval (v i) = 0) → ∀ i, p.eval (v i) = 0
  have : ∃ S, good S := by
    let M := homogeneousSubmodule ι k d
    have : Module.Finite k M := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg ..)
    let f (i : I) := LinearMap.ker ((aeval (v i)).toLinearMap.comp M.subtype)
    obtain ⟨S, h⟩ := Finset.exists_inf_le f
    exact ⟨S, fun p hp he i => h i (x := ⟨p,hp⟩) (Submodule.mem_finsetInf.mpr he)⟩
  obtain ⟨S, hS, hm⟩ := wellFounded_lt.has_min { S | good S } this
  change good S at hS
  refine ⟨S, fun i => ?_, hS⟩
  have : ¬ good (S.erase i) := fun h => hm _ h (Finset.erase_ssubset i.property)
  unfold good at this
  push Not at this
  obtain ⟨p,hp,he,j,hj⟩ := this
  refine ⟨p,hp,fun h => hj (hS p hp ?_ j), fun j h =>
    he _ (Finset.mem_erase.mpr ⟨fun e => h (Subtype.ext e), j.property⟩)⟩
  intro l hl
  by_cases e : l = i
  · exact e ▸ h
  · exact he l (Finset.mem_erase.mpr ⟨e,hl⟩)
namespace FreeSamples

section

variable (d) (v : I → ι → R) (φ : R →+* k)

private def span (S : Finset I) : Submodule k (MvPolynomial ι k) :=
  Submodule.span k { q | ∃ p : MvPolynomial ι R, p.IsHomogeneous d ∧
    (∀ i ∈ S, p.eval (v i) = 0) ∧ p.map φ = q }

private def Spans (S : Finset I) : Prop :=
  ∀ p : MvPolynomial ι k, p.IsHomogeneous d →
    (∀ i ∈ S, p.eval (φ ∘ v i) = 0) → p ∈ span d v φ S

private lemma empty : Spans d v φ ∅ := by
  intro p hp _
  rw [p.as_sum]
  refine Submodule.sum_mem _ fun e he => ?_
  have he' : e.degree = d := by rw [Finsupp.degree_eq_weight_one]; exact hp (mem_support_iff.mp he)
  have h : monomial e 1 ∈ span d v φ ∅ :=
    Submodule.subset_span ⟨_, isHomogeneous_monomial 1 he', by simp, by rw [map_monomial, map_one]⟩
  simpa only [smul_monomial, smul_eq_mul, mul_one] using (span d v φ ∅).smul_mem (p.coeff e) h

variable {d v φ} {S : Finset I} (h : FreeSamples d (fun i => φ ∘ v i))

include h

private lemma lift_ne (hs : Spans d v φ S) (i) (hi : i ∉ S) :
    ∃ p : MvPolynomial ι R, p.IsHomogeneous d ∧ φ (p.eval (v i)) ≠ 0 ∧
      ∀ j ∈ S, p.eval (v j) = 0 := by
  obtain ⟨q,hq,hqi,hqj⟩ := h i
  by_contra! hn
  have hz : span d v φ S ≤ LinearMap.ker (aeval (φ ∘ v i)).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨p,hp,hj,rfl⟩
    change (p.map φ).eval (φ ∘ v i) = 0
    rw [← map_eval]
    by_contra hne
    obtain ⟨j,hS,hne⟩ := hn p hp hne
    exact hne (hj j hS)
  exact hqi (hz (hs q hq fun j hj => hqj j (ne_of_mem_of_not_mem hj hi)))

private lemma spans (S : Finset I) : Spans d v φ S := by
  classical
  induction S using Finset.induction with
  | empty => exact empty d v φ
  | @insert i S hi ih =>
    obtain ⟨q,hq,ne,qz⟩ := lift_ne h ih i hi
    let c := q.eval (v i)
    let F : MvPolynomial ι k →ₗ[k] MvPolynomial ι k :=
      φ c • LinearMap.id - (aeval (φ ∘ v i)).toLinearMap.smulRight (q.map φ)
    have hh : span d v φ S ≤ Submodule.comap F (span d v φ (insert i S)) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨p,hp,hz,rfl⟩
      let M := homogeneousSubmodule ι R d
      refine Submodule.subset_span ⟨_, M.sub_mem (M.smul_mem c hp) (M.smul_mem (p.eval (v i)) hq), ?_, ?_⟩
      · intro j hj
        simp only [smul_eq_C_mul, map_sub, map_mul, eval_C]
        rcases Finset.mem_insert.mp hj with rfl|hj
        · exact sub_eq_zero.mpr (mul_comm ..)
        · rw [hz _ hj, qz _ hj, mul_zero, mul_zero, sub_self]
      · change map φ _ = φ c • _ - (p.map φ).eval _ • _
        rw [← map_eval]
        simp only [smul_eq_C_mul, map_sub, map_mul, map_C, LinearMap.id_coe, id_eq]
    intro p hp he
    have hh := hh (ih p hp fun j hj => he _ (Finset.mem_insert_of_mem hj))
    change φ c • p - p.eval (φ ∘ v i) • q.map φ ∈ span _ _ _ _ at hh
    rwa [he i (by simp), zero_smul, sub_zero, Submodule.smul_mem_iff _ ne] at hh

/-- Equations upstairs span the equations after specialization. -/
lemma mem_span [Finite I] {q : MvPolynomial ι k} (hq : q.IsHomogeneous d)
    (hz : ∀ i, q.eval (φ ∘ v i) = 0) :
    q ∈ Submodule.span k { q | ∃ p : MvPolynomial ι R, p.IsHomogeneous d ∧
      (∀ i, p.eval (v i) = 0) ∧ p.map φ = q } := by
  cases nonempty_fintype I
  simpa [span] using spans h Finset.univ q hq (fun i _ => hz i)

/-- Interpolation polynomials up to a common denominator. -/
lemma interpolate [Finite I] [DecidableEq I] :
    ∃ (c : R) (p : I → MvPolynomial ι R), φ c ≠ 0 ∧
      (∀ i, (p i).IsHomogeneous d) ∧
      ∀ i j, (p i).eval (v j) = if i = j then c else 0 := by
  cases nonempty_fintype I
  choose q hq he hz using fun i =>
    lift_ne h (spans h (Finset.univ.erase i)) i (Finset.notMem_erase _ _)
  let a i := (q i).eval (v i)
  let c := ∏ i, a i
  have ne : φ c ≠ 0 := by
    simp only [c, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => he i
  have hd i : a i ∣ c := Finset.dvd_prod_of_mem a (Finset.mem_univ i)
  choose r hr using hd
  refine ⟨c, fun i => r i • q i, ne,
    fun i => (homogeneousSubmodule ι R d).smul_mem _ (hq i), fun i j => ?_⟩
  dsimp only
  rw [smul_eq_C_mul, map_mul, eval_C]
  split
  · rename_i h
    subst j
    rw [mul_comm, hr i]
  · rename_i h
    rw [hz i j (by simp [Ne.symm h]), mul_zero]

end
end FreeSamples
end MvPolynomial
