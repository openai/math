module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Saved

/-!
# Approximation by ordinary proxies

Say we have a proxy for the comparison x ≼ y, at costs d b r,
when x can be approximated with error cost d by some tensor
with bit cost b that is affordable from y (ordinary restriction
with r bits of diagonal). This works on representatives of our
choice for construction and then transfers to any full demand
representative.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

variable {X K α β : Type} [Field K] [Finite X] [Nonempty X]

def Proxy (x y : Test X K) (d b r : ℝ) : Prop :=
  ∃ (α : Type) (_ : Finite α) (A : Format X α) (t v : α → K),
    x = Test.mk A t ∧
    (∀ i, Error (t i - v i) d) ∧
    (∀ i, Bits (v i) b) ∧
    Saved (Test.mk A v) y r

variable {x y z w : Test X K} {d b r s : ℝ}

namespace Proxy

omit [Nonempty X] in
/-- Select from an array along a match (as in the rectangle lemma). -/
theorem select [Finite α] [Finite β]
    {A : Format X α} {t : α → K} {B : Format X β} {u : β → K}
    (eq : Test.mk A t = Test.mk B u) :
    ∃ g : Gates B A K, ∀ i,
      (t i = 0 ∧ ∀ v, g.apply v i = 0) ∨
      (∃ j, t i = u j ∧ ∀ v, g.apply v i = v j) := by
  classical
  let := Fintype.ofFinite X
  let := Fintype.ofFinite β
  obtain ⟨R, h⟩ := Test.mk_eq_iff.mp eq
  let S x (i : A.Key x) (j : B.Key x) :=
    ∃ a b, R a b ∧ A.key x a = i ∧ B.key x b = j
  have unique {x i i' j j'} (p : S x i j) (q : S x i' j') :
      i = i' ↔ j = j' := by
    obtain ⟨a, b, r, rfl, rfl⟩ := p
    obtain ⟨a', b', r', rfl, rfl⟩ := q
    rw [Format.key_eq, Format.key_eq]
    exact h.fmt r r' x
  let P i j := ∀ x, S x (A.key x i) (B.key x j)
  have sub {i j} (p : R i j) : P i j := fun _ => ⟨_, _, p, rfl, rfl⟩
  have uniq {i i' j j'} (p : P i j) (q : P i' j') :
      i = i' ↔ j = j' := by
    constructor
    · rintro rfl
      exact B.sep fun x => (B.key_eq ..).mp ((unique (p x) (q x)).mp rfl)
    · rintro rfl
      exact A.sep fun x => (A.key_eq ..).mp ((unique (p x) (q x)).mpr rfl)
  have coeff {i j} (p : P i j) : t i = u j := by
    by_cases h₁ : t i ≠ 0
    · obtain ⟨j', r⟩ := h.left _ h₁
      cases (uniq p (sub r)).mp rfl
      exact h.coeff r
    by_cases h₂ : u j ≠ 0
    · obtain ⟨i', r⟩ := h.right _ h₂
      cases (uniq p (sub r)).mpr rfl
      exact h.coeff r
    rw [not_ne_iff.mp h₁, not_ne_iff.mp h₂]
  let g : Gates B A K := Gates.ofMatrix fun x => Matrix.of (fun i j => if S x i j then 1 else 0)
  refine ⟨g, fun i => ?_⟩
  have cf (j) : g.coeff i j = if P i j then 1 else 0 := by
    simp only [Gates.coeff, finprod_eq_prod_of_fintype, g, Gates.ofMatrix_val, Matrix.of_apply]
    split
    · next p => exact Finset.prod_eq_one fun x _ => ite_eq_left (p x)
    · next p =>
        obtain ⟨x, hx⟩ := not_forall.mp p
        exact Finset.prod_eq_zero (Finset.mem_univ x) (ite_eq_right hx)
  by_cases hi : ∃ j, P i j
  · obtain ⟨j, p⟩ := hi
    refine .inr ⟨j, coeff p, fun v => ?_⟩
    have iffP (k) : P i k ↔ k = j :=
      ⟨fun q => (uniq q p).mp rfl, by rintro rfl; exact p⟩
    simp [Gates.apply, finsum_eq_sum_of_fintype, cf, iffP]
  · push Not at hi
    refine .inl ⟨?_, fun v => by simp [Gates.apply, cf, hi]⟩
    by_contra ne
    obtain ⟨j, r⟩ := h.left _ ne
    exact hi j (sub r)

theorem get [Finite α] {A : Format X α} {t : α → K} (h : Proxy (Test.mk A t) y d b r)
    (full : A.IsFull) :
    ∃ v, (∀ i, Error (t i - v i) d) ∧ (∀ i, Bits (v i) b) ∧ Saved (Test.mk A v) y r := by
  obtain ⟨β, _, B, u, w, eq, err, bit, hr⟩ := h
  obtain ⟨g, hg⟩ := select eq
  refine ⟨_, fun i => ?_, fun i => ?_, hr.left (g.restricts full w)⟩
  · rcases hg i with ⟨e, h⟩|⟨j, e, h⟩
    · rw [e, h, sub_zero]; exact .zero
    · rw [e, h]; exact err j
  · rcases hg i with ⟨_, h⟩|⟨j, _, h⟩
    · rw [h]; exact .zero
    · rw [h]; exact bit j

theorem mono [CharZero K] {d' b' r'} (h : Proxy x y d b r)
    (hd : d ≤ d') (hb : b ≤ b') (hr : r ≤ r') :
    Proxy x y d' b' r' := by
  obtain ⟨α, _, A, t, v, e, f, g, s⟩ := h
  exact ⟨α, inferInstance, A, t, v, e, fun i => (f i).mono hd,
    fun i => (g i).mono hb, s.mono hr⟩

theorem pay (h : Proxy x y d b r) (k : Saved y z s) : Proxy x z d b (r+s) := by
  obtain ⟨α, _, A, t, v, e, f, g, l⟩ := h
  exact ⟨α, inferInstance, A, t, v, e, f, g, l.trans k⟩

theorem exact_proxy [Finite α] {A : Format X α} {t : α → K}
    (ht : ∀ i, Bits (t i) b) (hr : Saved (Test.mk A t) y r) :
    Proxy (Test.mk A t) y d b r :=
  ⟨α, inferInstance, A, t, t, rfl, fun _ => by rw [sub_self]; exact .zero, ht, hr⟩

theorem zero : Proxy 0 y d b r :=
  exact_proxy (A := Format.triv (α := Empty)) (t := 0) (fun _ => Bits.zero) (Saved.zero _ _)

theorem times [CharZero K] [Finite α] (h : Proxy x y d b r)
    (A : Format X α) {t : α → K} (bit : ∀ i, Bits (t i) s) :
    Proxy (x * Test.mk A t) (y * Test.mk A t) (d+s) (b+s) r := by
  obtain ⟨β, _, B, u, v, rfl, err, g, hr⟩ := h
  refine ⟨β × α, inferInstance, B.prod A, outer u t, outer v t, Test.mk_mul ..,
    fun i => ?_, fun i => (g _).mul (bit _), ?_⟩
  · rw [outer, outer, ← sub_mul]
    exact (err _).mul (bit _)
  · rw [← Test.mk_mul]
    simpa using hr.mul (Saved.refl (Test.mk A t))

variable [SpectrumAPI]

theorem add (h : Proxy x y d b r) (k : Proxy z w d b r) : Proxy (x+z) (y+w) d b r := by
  obtain ⟨α, _, A, t, u, rfl, err, g, hr⟩ := h
  obtain ⟨β, _, B, t', u', rfl, err', g', hr'⟩ := k
  refine ⟨α ⊕ β, inferInstance, A.coprod B, Sum.elim t t', Sum.elim u u',
    Test.mk_add .., ?_, ?_, ?_⟩
  · rintro (i|i)
    · exact err i
    · exact err' i
  · rintro (i|i)
    · exact g i
    · exact g' i
  · rw [← Test.mk_add]
    exact hr.add hr'

theorem sum {ι : Type} {s : Finset ι} {f g : ι → Test X K}
    (h : ∀ i ∈ s, Proxy (f i) (g i) d b r) :
    Proxy (∑ i ∈ s, f i) (∑ i ∈ s, g i) d b r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (y := (0 : Test X K)) (d := d) (b := b) (r := r))
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun j hj => h j (by simp [hj]))

theorem mul_cast (h : Proxy x y d b r) (k : ℕ) :
    Proxy (x * (k : Test X K)) (y * (k : Test X K)) d b r := by
  induction k with
  | zero =>
    rw [Nat.cast_zero, mul_zero, mul_zero]
    exact zero
  | succ _ ih =>
    rw [Nat.cast_succ, mul_add_one, mul_add_one]
    exact ih.add h

theorem binomial (n : ℕ)
    (h : ∀ i ≤ n, Proxy (x^i * z^(n-i)) (y^i * w^(n-i)) d b r) :
    Proxy ((x+z)^n) ((y+w)^n) d b r := by
  rw [add_pow, add_pow]
  exact sum (fun i hi => (h i (by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hi)).mul_cast _)

end Proxy
end OAI.NumberTheory.Langlands.Tensor.Modular
