module

public import OAI.RingTheory.Grading.Coaction
public import OAI.RingTheory.Dimension.MonomialIndependence

/-!
# Independence of homogeneous elements

Nonzero homogeneous elements of distinct degrees are linearly independent
over the degree-zero scalars. Independence of the degrees over the integers
gives algebraic independence of the elements. Conversely, when each
homogeneous piece has dimension at most one, algebraic independence forces
independence of the degrees.
-/

@[expose] public section

open Function Set

open OAI.RingTheory.Dimension

namespace OAI.RingTheory.Grading

variable {Γ A k ι : Type*} [CommRing A] [CommRing k]

section Monoid

variable [AddCommMonoid Γ]

variable (G : Grading Γ A) {d : ι → Γ} {x : ι → A}

lemma hasDegree_monomialProduct (hx : ∀ i, G.HasDegree (d i) (x i)) (a : ι →₀ ℕ) :
    G.HasDegree (Finsupp.linearCombination ℕ d a) (monomialProduct x a) := by
  rw [Finsupp.linearCombination_apply, monomialProduct_def]
  exact G.hasDegree_prod (fun i _ => (hx i).pow _)

variable (k) [Algebra k A] [G.DegreeZeroScalars k]

lemma degreeZeroScalars_adjoin {s : Set A} (h : ∀ x ∈ s, G.HasDegree 0 x) : G.DegreeZeroScalars (Algebra.adjoin k s) where
  hasDegree := by
    rintro ⟨a, ha⟩
    change G.HasDegree 0 a
    induction ha using Algebra.adjoin_induction with
    | mem => exact h _ ‹_›
    | algebraMap => exact G.hasDegree_algebraMap _
    | add _ _ _ _ a b => exact a.add b
    | mul _ _ _ _ a b => simpa only [add_zero] using a.mul b

variable [IsDomain A] [FaithfulSMul k A]

lemma linearIndependent_of_injective (hx : ∀ i, G.HasDegree (d i) (x i))
    (hn : ∀ i, x i ≠ 0) (hd : Injective d) : LinearIndependent k x := by
  rw [linearIndependent_iff']
  intro s c h i hi
  replace h := congrArg (G.proj (d i)) h
  rw [map_zero, map_sum, Finset.sum_eq_single_of_mem i hi,
    ((hx i).smul _).proj_eq, Algebra.smul_def, mul_eq_zero] at h
  · exact (FaithfulSMul.algebraMap_injective k A)
      (by rw [h.resolve_right (hn i), map_zero])
  · exact fun j _ hji => ((hx j).smul _).proj_eq_zero (hd.ne hji)

lemma algebraicIndependent_of_nat (hx : ∀ i, G.HasDegree (d i) (x i))
    (hn : ∀ i, x i ≠ 0) (hd : LinearIndependent ℕ d) :
    AlgebraicIndependent k x := by
  rw [algebraicIndependent_iff_linearIndependent_monomialProduct]
  exact G.linearIndependent_of_injective k (G.hasDegree_monomialProduct hx) (monomialProduct_ne_zero hn) hd

lemma transcendental_of_injective {a : A} {g : Γ} (ha : G.HasDegree g a)
    (hn : a ≠ 0) (hg : Injective (fun n : ℕ => n • g)) :
    Transcendental k a := by
  rw [transcendental_iff_linearIndependent_pow]
  exact G.linearIndependent_of_injective k (fun _ => ha.pow _) (fun _ => pow_ne_zero _ hn) hg

end Monoid

section Group

variable [AddCommGroup Γ] (G : Grading Γ A) {d : ι → Γ} {x : ι → A}
variable (k) [Algebra k A] [G.DegreeZeroScalars k] [IsDomain A] [FaithfulSMul k A]

lemma algebraicIndependent (hx : ∀ i, G.HasDegree (d i) (x i))
    (hn : ∀ i, x i ≠ 0) (hd : LinearIndependent ℤ d) :
    AlgebraicIndependent k x :=
  G.algebraicIndependent_of_nat k hx hn (hd.restrict_scalars' _)

lemma transcendental_of_forall_nsmul_ne_zero {a : A} {g : Γ} (ha : G.HasDegree g a)
    (hn : a ≠ 0) (hg : ∀ n : ℕ, 0 < n → n • g ≠ 0) :
    Transcendental k a := by
  refine G.transcendental_of_injective k ha hn fun n m h => ?_
  change n • g = m • g at h
  rcases lt_trichotomy n m with he|he|he
  · exact (hg _ (Nat.sub_pos_of_lt he) (by rw [sub_nsmul _ he.le, ← h, add_neg_cancel])).elim
  · exact he
  · exact (hg _ (Nat.sub_pos_of_lt he) (by rw [sub_nsmul _ he.le, ← h, add_neg_cancel])).elim

variable {k} in
lemma exists_nsmul_eq_zero {a : A} {g : Γ} (ha : G.HasDegree g a)
    (hn : a ≠ 0) (halg : IsAlgebraic k a) :
    ∃ n : ℕ, 0 < n ∧ n • g = 0 := by
  by_contra! h
  exact G.transcendental_of_forall_nsmul_ne_zero k ha hn h halg

end Group

section

variable [AddCommMonoid Γ] (G : Grading Γ A) {d : ι → Γ} {x : ι → A}
variable [Algebra k A] [Nontrivial k]
variable (prop : ∀ {g a b}, G.HasDegree g a → G.HasDegree g b → b ≠ 0 → ∃ c : k, a = c • b)
include prop

lemma injective_of_linearIndependent (hx : ∀ i, G.HasDegree (d i) (x i))
    (hli : LinearIndependent k x) : Injective d := by
  intro i j hij
  obtain ⟨c, hc⟩ := prop (hij ▸ hx i) (hx j) (hli.ne_zero j)
  exact hli.eq_of_smul_apply_eq_smul_apply 1 c i j one_ne_zero (by rwa [one_smul])

lemma linearIndependent_nat_of_algebraicIndependent (hx : ∀ i, G.HasDegree (d i) (x i))
    (hai : AlgebraicIndependent k x) : LinearIndependent ℕ d :=
  G.injective_of_linearIndependent prop (G.hasDegree_monomialProduct hx)
    (AlgebraicIndependent.linearIndependent_monomialProduct hai)

end

end OAI.RingTheory.Grading
