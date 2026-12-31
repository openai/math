module

public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Sparse wires

Our registers support internal integral matrices which are finite ± sums of partial
permutations. They are rich enough for all gates and sums in the reading argument, but
sparse enough to respect rebasings by polygon heaters. (Allowing arbitrary matrices of
bounded entries would not in itself explain this compatibility.)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Matrix Kronecker Classical

variable {R S : Type*} [Semiring R] [Semiring S]
variable {A B C D : Type*}

/-- Matrix of a function of basis indices. -/
def wire (R : Type*) [Semiring R] (f : A → B) : Matrix B A R :=
  of fun b a => if b = f a then 1 else 0

lemma wire_apply [DecidableEq B] (f : A → B) (b : B) (a : A) :
    (wire R f b a : R) = if b = f a then 1 else 0 := by
  unfold wire
  simp

lemma map_wire (g : R →+* S) (f : A → B) :
    (wire R f).map g = wire S f := by
  ext
  simp [wire_apply, apply_ite g]

lemma wire_id [DecidableEq A] : wire R (@id A) = 1 := by
  ext
  simp [wire_apply, one_apply]

lemma mul_wire_apply [Fintype B] (M : Matrix C B R) (f : A → B) (c : C) (a : A) :
    (M * wire R f) c a = M c (f a) := by
  simp [mul_apply, wire_apply, mul_ite]

lemma wire_T_mul_apply [Fintype B] (f : A → B) (M : Matrix B C R) (a : A) (c : C) :
    ((wire R f)ᵀ * M) a c = M (f a) c := by
  simp [mul_apply, wire_apply, ite_mul]

lemma wire_mul_wire [Fintype B] (g : B → C) (f : A → B) :
    wire R g * wire R f = wire R (g ∘ f) := by
  ext
  rw [mul_wire_apply]
  simp [wire_apply]

lemma wire_symm (e : A ≃ B) : wire R e.symm = (wire R e)ᵀ := by
  ext a b
  simp [wire_apply, e.eq_symm_apply, eq_comm]

lemma wire_mul_apply [Fintype A] (e : A ≃ B) (M : Matrix A C R) (b : B) (c : C) :
    (wire R e * M) b c = M (e.symm b) c := by
  simpa only [wire_symm, transpose_transpose] using wire_T_mul_apply e.symm M b c

lemma wire_kron_wire (f : A → B) (g : C → D) :
    wire R f ⊗ₖ wire R g = wire R (Prod.map f g) := by
  ext ⟨b, d⟩ ⟨a, c⟩
  by_cases h : b = f a <;> simp [wire_apply, h]

/-- A partial permutation matrix. -/
structure Partial (M : Matrix B A ℤ) : Prop where
  bit (b a) : M b a ≠ 0 → M b a = 1
  at_row (b) {a a'} : M b a ≠ 0 → M b a' ≠ 0 → a = a'
  at_col (a) {b b'} : M b a ≠ 0 → M b' a ≠ 0 → b = b'

namespace Partial

lemma transpose {M : Matrix B A ℤ} (h : Partial M) : Partial Mᵀ :=
  ⟨fun _ _ => h.bit _ _, fun _ => h.at_col _, fun _ => h.at_row _⟩

lemma of_injective {f : A → B} (hf : Function.Injective f) : Partial (wire ℤ f) := by
  constructor
  · simp [wire_apply]
  · simp only [wire_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact fun _ _ _ h k => hf (h.symm.trans k)
  · simp only [wire_apply, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not]
    exact fun _ _ _ h k => h.trans k.symm

lemma one (A : Type*) [DecidableEq A] : Partial (1 : Matrix A A ℤ) :=
  wire_id (R := ℤ) (A := A) ▸ of_injective Function.injective_id

lemma mul [Fintype B] {M : Matrix C B ℤ} {N : Matrix B A ℤ} (h : Partial M) (k : Partial N) :
    Partial (M * N) := by
  have aux {c a} (hne : (M * N) c a ≠ 0) : ∃ b, M c b ≠ 0 ∧ N b a ≠ 0 := by
    rw [mul_apply] at hne
    obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    exact ⟨b, mul_ne_zero_iff.mp hb⟩
  constructor
  · intro c a ne
    obtain ⟨b, hb, hb'⟩ := aux ne
    rw [mul_apply, Finset.sum_eq_single_of_mem b (Finset.mem_univ _), h.bit _ _ hb,
        k.bit _ _ hb', one_mul]
    intro y _ hy
    have hy' : M c y = 0 := by_contra fun hne => hy (h.at_row _ hne hb)
    rw [hy', zero_mul]
  · intro c a a' ha ha'
    obtain ⟨b, hb, hk⟩ := aux ha
    obtain ⟨d, hd, hk'⟩ := aux ha'
    obtain rfl := h.at_row _ hb hd
    exact k.at_row _ hk hk'
  · intro a c c' hc hc'
    obtain ⟨b, hb, hk⟩ := aux hc
    obtain ⟨d, hd, hk'⟩ := aux hc'
    obtain rfl := k.at_col _ hk hk'
    exact h.at_col _ hb hd

lemma kron {M : Matrix B A ℤ} {N : Matrix D C ℤ} (h : Partial M) (k : Partial N) :
    Partial (M ⊗ₖ N) := by
  constructor <;> simp only [kroneckerMap_apply, mul_ne_zero_iff]
  · rintro _ _ ⟨h₁, h₂⟩
    rw [h.bit _ _ h₁, k.bit _ _ h₂, one_mul]
  · rintro _ _ _ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    exact Prod.ext (h.at_row _ h₁ h₁') (k.at_row _ h₂ h₂')
  · rintro _ _ _ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩
    exact Prod.ext (h.at_col _ h₁ h₁') (k.at_col _ h₂ h₂')

end Partial
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
