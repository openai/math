module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Digit
public import OAI.NumberTheory.Langlands.ResRing
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Marker duality for finite chain rings

Use orthogonality with an additive character detecting a nonzero
multiple of each nonzero element, which exists simply by detecting
one common nonzero multiple.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.DualOK

variable {R : Type} [CommRing R] [Fintype R] [Nontrivial R]


private lemma primitive (total : ∀ x y : R, x ∣ y ∨ y ∣ x) :
    ∃ ψ : AddChar R ℂ, ∀ x : R, x ≠ 0 → ∃ y, ψ (y*x) ≠ 1 := by
  classical
  have aux (s : Finset R) : ∃ c : R, c ≠ 0 ∧ ∀ x ∈ s, x ≠ 0 → x ∣ c := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,one_ne_zero,by simp⟩
    | @insert x s _ ih =>
      obtain ⟨c,hc,h⟩ := ih
      by_cases hx : x = 0
      · exact ⟨c,hc,by simpa [hx] using h⟩
      rcases total x c with le|le
      · exact ⟨c,hc,by simpa [le] using h⟩
      · refine ⟨x,hx,fun y hy h0 => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl|hy
        · exact dvd_rfl
        exact (h y hy h0).trans le
  obtain ⟨c,hc,h⟩ := aux Finset.univ
  obtain ⟨ψ,hψ⟩ := AddChar.exists_apply_ne_zero.mpr hc
  refine ⟨ψ, fun x hx => ?_⟩
  obtain ⟨y,rfl⟩ := h x (Finset.mem_univ _) hx
  exact ⟨y,by rwa [mul_comm]⟩

private lemma cancel {X : Type} [AddGroup X] [Fintype X] {f : X → ℂ}
    (x : X) (h : f x ≠ 1) (hf : ∀ y, f (x+y) = f x * f y) : ∑ y, f y = 0 := by
  have e := Equiv.sum_comp (Equiv.addLeft x) f
  simp only [Equiv.coe_addLeft, hf, ← Finset.mul_sum] at e
  by_contra hn
  exact h (mul_right_cancel₀ hn (by simpa using e))

lemma of_total (total : ∀ x y : R, x ∣ y ∨ y ∣ x) : DualOK R where
  card {ι} _ A := by
    classical
    obtain ⟨ψ,hψ⟩ := primitive total
    have col (y : ι → R) :
        ∑ x : A, ψ (x.val ⬝ᵥ y) = if y ∈ orth A then (Fintype.card A : ℂ) else 0 := by
      split
      next h =>
        have : ∀ x : A, x.val ⬝ᵥ y = 0 := fun x => h x x.prop
        simp [this]
      next h =>
        rw [mem_orth] at h
        push Not at h
        obtain ⟨x,hx,h⟩ := h
        obtain ⟨c,hc⟩ := hψ _ h
        refine cancel ⟨c • x,A.smul_mem _ hx⟩ ?_ ?_
        · simpa [smul_dotProduct] using hc
        · simp [add_dotProduct,AddChar.map_add_eq_mul]
    have row (x : A) :
        ∑ y, ψ (x.val ⬝ᵥ y) = if x = 0 then (Fintype.card (ι → R) : ℂ) else 0 := by
      split
      · rename_i h; simp [h]
      next h =>
        obtain ⟨i,hi⟩ := Function.ne_iff.mp (Subtype.val_injective.ne h)
        obtain ⟨c,hc⟩ := hψ _ hi
        refine cancel (Pi.single i c) ?_ ?_
        · rwa [dotProduct_single,mul_comm]
        · simp [dotProduct_add,AddChar.map_add_eq_mul]
    have e : ∑ x : A, ∑ y, ψ (x.val ⬝ᵥ y) = Fintype.card (ι → R) := by simp [row]
    rw [Finset.sum_comm] at e
    simp_rw [col] at e
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at e
    simp_rw [Nat.card_eq_fintype_card]
    rw [mul_comm, Fintype.card_subtype]
    exact_mod_cast e

lemma resRing (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (n : ℕ) [NeZero n] : DualOK (ResRing K n) := by
  let := Fintype.ofFinite (ResRing K n)
  apply of_total
  intro x y
  obtain ⟨a,rfl⟩ := integers.reduce_surjective _ _ x
  obtain ⟨b,rfl⟩ := integers.reduce_surjective _ _ y
  exact (ValuationRing.dvd_total a b).imp (map_dvd _) (map_dvd _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.DualOK
