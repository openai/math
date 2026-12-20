module

public import OAI.NumberTheory.RankCircuits.NSA.RSumMore
public import OAI.NumberTheory.RankCircuits.NSA.StdPart

/-!
# Finite subsums
-/

@[expose] public section

namespace OAI.NumberTheory.ShaFiniteness.RC
open OAI.NumberTheory.RankCircuits NSA Growth
set_option synthInstance.maxSize 4096

universe u
variable {G : Scale} {I : Obj.{u}} {ι : Type*}

section
variable {f : I → G.R} {e : ι → I} (hf : Legal f)
include hf

theorem exists_sumOn (he : Function.Injective e) (F : Finset ι) :
    ∃ t : HFinset I, ∃ _ : G.Light t, (∀ i, i ∈ t ↔ ∃ x ∈ F, i = e x) ∧
      Scale.sumOn t f = ∑ x ∈ F, f (e x) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨∅,inferInstance,?_,?_⟩
    · intro i
      simp
      standardize; simp
    · rw [Scale.sumOn_empty hf,Finset.sum_empty]
  | insert x F h ih =>
    obtain ⟨t,l,k,u⟩ := ih
    refine ⟨insert (e x) t,inferInstance,?_,?_⟩
    · simp [k]
    · rw [Scale.sumOn_insert _ _ hf, u, Finset.sum_insert h]
      simpa [k,he.eq_iff]

variable {s : HFinset I} [G.Light s]

theorem sumOn_eq (he : Function.Injective e) (F : Finset ι)
    (h : ∀ x ∈ F, e x ∈ s)
    (supp : ∀ i ∈ s, (∀ x ∈ F, i ≠ e x) → f i = 0) :
    Scale.sumOn s f = ∑ x ∈ F, f (e x) := by
  obtain ⟨t,l,k,r⟩ := exists_sumOn hf he F
  rw [← r]
  refine (Scale.sumOn_subset hf ?_ ?_).symm
  · intro i hi
    obtain ⟨x,hx,rfl⟩ := (k i).mp hi
    exact h x hx
  · simpa only [k, not_exists, not_and] using supp

theorem sum_le_sumOn (he : Function.Injective e) (F : Finset ι)
    (h : ∀ x ∈ F, e x ∈ s) (nn : ∀ i ∈ s, 0 ≤ f i) :
    ∑ x ∈ F, f (e x) ≤ Scale.sumOn s f := by
  obtain ⟨t,l,k,r⟩ := exists_sumOn hf he F
  rw [← r]
  refine Scale.sumOn_le_of_subset hf ?_ (fun i hi _ => nn i hi)
  intro i hi
  obtain ⟨x,hx,rfl⟩ := (k i).mp hi
  exact h x hx
end

section
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]

theorem st_sum (s : Finset ι) {f : ι → K} {r : ι → ℝ}
    (h : ∀ i ∈ s, HasSt (f i) (r i)) :
    HasSt (∑ i ∈ s, f i) (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact HasSt.zero
  | insert i s hn ih =>
    rw [Finset.sum_insert hn,Finset.sum_insert hn]
    exact (h i (by simp)).add <| ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
end

end OAI.NumberTheory.ShaFiniteness.RC
