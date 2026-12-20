module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-! Euler product in a free multiplicative system. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.FreeEuler

open Set Filter
open scoped ENNReal

variable {I A : Type*} [CancelCommMonoid A]

/-- Atoms of a cancellative monoid with unique prime behavior. -/
structure Atoms (I A : Type*) [CancelCommMonoid A] where
  g : I → A
  clean : I → A → Prop
  base (i) : clean i 1
  avoid (i j) : i ≠ j → ∀ a, clean i a → clean i (g j * a)
  dirty (i a) : ¬ clean i (g i * a)
  gen (p : A → Prop) : p 1 → (∀ i a, p a → p (g i * a)) → ∀ a, p a

namespace Atoms

variable (S : Atoms I A)

lemma cancel (i) {a b} (ha : S.clean i a) (hb : S.clean i b) (n m : ℕ)
    (h : S.g i ^ n * a = S.g i ^ m * b) : n = m ∧ a = b := by
  induction n generalizing m with
  | zero =>
    rw [pow_zero, one_mul] at h
    cases m with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ m =>
      rw [pow_succ', mul_assoc] at h
      exact (S.dirty i _ (h ▸ ha)).elim
  | succ n ih =>
    rw [pow_succ', mul_assoc] at h
    cases m with
    | zero =>
      rw [pow_zero, one_mul] at h
      exact (S.dirty i _ (h.symm ▸ hb)).elim
    | succ m =>
      rw [pow_succ', mul_assoc (S.g i) _ b] at h
      simpa using ih m (mul_left_cancel h)

lemma piece (χ : A →* ℝ≥0∞) (s : Finset I) :
    ∃ U : Set A, 1 ∈ U ∧
      (∀ i ∈ s, ∀ a ∈ U, S.g i * a ∈ U) ∧
      (∀ i ∉ s, ∀ a ∈ U, S.clean i a) ∧
      (∑' a : U, χ a) = ∏ i ∈ s, ∑' n : ℕ, (χ (S.g i))^n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact ⟨{1}, by simp [S.base]⟩
  | @insert i s hi ih =>
    obtain ⟨U,h1,hg,hc,he⟩ := ih
    let e (p : ℕ × U) := S.g i ^ p.1 * p.2.val
    have hinj : Function.Injective e := by
      rintro ⟨m,a⟩ ⟨n,b⟩ h
      obtain ⟨hm,ha⟩ := S.cancel i (hc i hi _ a.property) (hc i hi _ b.property) m n h
      exact Prod.ext hm (Subtype.ext ha)
    refine ⟨range e, ⟨⟨0,⟨1,h1⟩⟩, by simp [e]⟩, ?_, ?_, ?_⟩
    · rintro j hj _ ⟨⟨n,a⟩,rfl⟩
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact ⟨⟨n+1,a⟩, by simp [e, pow_succ', mul_assoc]⟩
      · exact ⟨⟨n,⟨_,hg _ hj _ a.property⟩⟩, mul_left_comm ..⟩
    · rintro j hj _ ⟨⟨n,a⟩,rfl⟩
      simp only [Finset.mem_insert, not_or] at hj
      change S.clean j (S.g i ^ n * a.val)
      induction n with
      | zero => simpa using hc _ hj.2 _ a.property
      | succ n ihn =>
        rw [pow_succ', mul_assoc]
        exact S.avoid j i hj.1 _ ihn
    · rw [← (Equiv.ofInjective e hinj).tsum_eq, Finset.prod_insert hi, ← he]
      change (∑' p : ℕ × U, χ (S.g i ^ p.1 * p.2.val)) = _
      simp_rw [map_mul, map_pow, ENNReal.tsum_prod
        (f := fun (m : ℕ) (a : U) ↦ χ (S.g i)^m * χ a), ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_right]

lemma euler (χ : A →* ℝ≥0∞) :
    HasProd (fun i ↦ ∑' n : ℕ, (χ (S.g i))^n) (∑' a, χ a) := by
  classical
  choose U h1 hg _ he using S.piece χ
  have h (a : A) : ∀ᶠ s in atTop, a ∈ U s := by
    refine S.gen (fun b ↦ ∀ᶠ s in atTop, b ∈ U s) (Eventually.of_forall h1) ?_ a
    intro i b hb
    filter_upwards [eventually_finset_mem_atTop i, hb] with s hi hb' using hg s _ hi _ hb'
  apply tendsto_order.2
  constructor
  · intro x hx
    rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hx
    obtain ⟨s,hs⟩ := hx
    filter_upwards [s.eventually_all.2 (fun a _ ↦ h a)] with t ht
    rw [← he, tsum_subtype]
    refine hs.trans_le (le_trans ?_ (ENNReal.sum_le_tsum (s := s)))
    exact Finset.sum_le_sum fun a ha ↦ by rw [indicator_of_mem (ht a ha)]
  · intro x hx
    filter_upwards with s
    rw [← he, tsum_subtype]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (fun a ↦ ?_)) hx
    by_cases ha : a ∈ U s <;> simp [ha]

end Atoms

end OAI.NumberTheory.RankCircuits.FreeEuler
