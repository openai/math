module

public import OAI.NumberTheory.Langlands.LatticeModifications.Two.Flags

/-!
# Frobenius-fixed ⇔ spanned by vectors with coefficients fixed by Frobenius
-/

@[expose] public section
noncomputable section
open CategoryTheory Function
namespace OAI.NumberTheory.Langlands.LatticeModifications.Two
open AG Space

variable {k : Type} [Field k] {A B C : CommAlgCat.{0} k}
    {q n i j : ℕ}

section

open Finset
variable {ι : Type} (σ : k →+* k)

private lemma pivot (U : Submodule k (ι → k))
    (h : ∀ x ∈ U, (fun i => σ (x i)) ∈ U)
    (s : Finset ι) (x : ι → k) (hx : x ∈ U) (hs : ∀ i ∉ s, x i = 0) :
    x ∈ Submodule.span k {y ∈ U | ∀ i, σ (y i) = y i} := by
  classical
  induction s using Finset.strongInductionOn generalizing x with
  | _ s ih =>
    by_cases z : x = 0
    · subst x; exact zero_mem _
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by by_contra! hz; exact z (funext hz)
    have js : j ∈ s := by by_contra n; exact hj (hs j n)
    let y := (x j)⁻¹ • x
    have hy : y ∈ U := U.smul_mem _ hx
    have ys (i) (hi : i ∉ s) : y i = 0 := by simp [y,hs i hi]
    have yj : y j = 1 := inv_mul_cancel₀ hj
    rw [show x = x j • y by exact (smul_inv_smul₀ hj _).symm]
    apply Submodule.smul_mem
    by_cases f : ∀ i, σ (y i) = y i
    · exact Submodule.subset_span ⟨hy,f⟩

    obtain ⟨i,hi⟩ := not_forall.mp f
    have im : i ∈ s := by by_contra n; exact hi (by rw [ys i n,map_zero])
    let d := (fun i => σ (y i)) - y
    have hd : d ∈ U := sub_mem (h y hy) hy
    have ds (i) (hi : i ∉ s) : d i = 0 := by simp [d,ys i hi]
    let c := y i / d i
    rw [← sub_add_cancel y (c • d)]
    apply add_mem
    · apply ih _ (erase_ssubset im) _ (sub_mem hy (U.smul_mem _ hd))
      intro a na
      change y a - c * d a = 0
      by_cases e : a = i
      · have ne : d i ≠ 0 := sub_ne_zero.mpr hi
        rw [e,show c * d i = y i from div_mul_cancel₀ _ ne,sub_self]
      · have n : a ∉ s := fun p => na (mem_erase.mpr ⟨e,p⟩)
        rw [ys a n,ds a n,mul_zero,sub_self]
    · apply Submodule.smul_mem
      apply ih _ (erase_ssubset js) d hd
      intro a na
      by_cases e : a = j
      · simp [e,d,yj]
      · exact ds a (fun p => na (mem_erase.mpr ⟨e,p⟩))

lemma fixed_generated {ι : Type} [Finite ι] (U : Submodule k (ι → k))
    (h : ∀ x ∈ U, (fun i => σ (x i)) ∈ U) :
    Submodule.span k {x ∈ U | ∀ i, σ (x i) = x i} = U := by
  have := Fintype.ofFinite ι
  exact le_antisymm (Submodule.span_le.mpr (fun _ hm => hm.1))
    (fun x hx => pivot σ U h univ x hx (by simp))

end


lemma fixed_iff_spanned (q) [Power k q] (U : Plane k n i (CommAlgCat.of k k)) :
    (F q).app U = U ↔
      Submodule.span k {x : Fin n → k | x ∈ U.kernel ∧ ∀ i, x i ^ q = x i} = U.kernel := by
  let σ := power q (CommAlgCat.of k k)
  have h := map_le (f := σ) (U := U) rfl
  constructor
  · intro e
    apply fixed_generated σ U.kernel
    intro x hx
    have : (ρ n σ) x ∈ ((F q).app U).kernel := h hx
    rwa [e] at this
  · intro e
    have le : U.kernel ≤ ((F q).app U).kernel := e.ge.trans
      (Submodule.span_le.mpr (fun x hx => by
        have eq : ρ n σ x = x := funext hx.2
        exact eq ▸ show (ρ n σ) x ∈ ((F q).app U).kernel from h hx.1))
    refine QuotientPoint.ext (le_antisymm (fun x hx => ?_) le)
    refine (Submodule.Quotient.mk_eq_zero _).mp
      (U.hasRank.injective_of_surjective ((F q).app U).hasRank
        (Submodule.factor_surjective le) ?_)
    rw [map_zero]
    exact (Submodule.Quotient.mk_eq_zero _).mpr hx

end OAI.NumberTheory.Langlands.LatticeModifications.Two
