module

public import OAI.NumberTheory.Transcendence.Curves.Paths.TWordsCore
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Algebra.Ring.GeomSum

/-!
# Word basis, universal property, filtration and substitution

For finite alphabets, `Series.eval` is the universal property of the finite
truncations. In the infinite length case, homomorphisms taking letters
to the augmentation ideal are automatically filtration-continuous
(since we only have finitely many letters). We deduce an extensionality
lemma and construct substitution.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves

variable {α β γ R S T : Type*} {b c d : Bound} {l : List α} {m n : ℕ}

def Word.equiv : Word α n ≃ (Σ i : Fin (n+1), List.Vector α i.val) where
  toFun w := ⟨⟨w.val.length, Nat.lt_succ_iff.mpr w.isLe⟩, w.val, rfl⟩
  invFun
    | ⟨i, v⟩ => ⟨v.val, by rw [v.property]; exact Nat.lt_succ_iff.mp i.isLt⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨_,_⟩, l, h⟩
    cases h
    rfl

instance [Finite α] : Fintype (Word α n) := by
  letI := Fintype.ofFinite α
  exact Fintype.ofEquiv _ Word.equiv.symm

theorem Word.card [Fintype α] :
    Fintype.card (Word α n) =
      ∑ i : Fin (n+1), Fintype.card α ^ i.val := by
  rw [Fintype.card_congr Word.equiv]
  simp

namespace Series

instance [Finite α] [Finite R] : Fintype (TWords R α n) := by
  classical
  letI := Fintype.ofFinite R
  exact Fintype.ofEquiv _ coeffEquiv.symm

theorem card [Finite α] [Fintype R] :
    Fintype.card (TWords R α n) = Fintype.card R ^ Fintype.card (Word α n) := by
  classical
  rw [Fintype.card_congr coeffEquiv, Fintype.card_fun]

section
variable (S) [Semiring S] [AddCommMonoid R] [Module S R]

def coeffEquivₗ : Series R α b ≃ₗ[S] (BWord α b → R) where
  __ := coeffEquiv
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem coeffEquivₗ_apply (f : Series R α b) : coeffEquivₗ S f = f.coeff := rfl

@[simp] theorem coeffEquivₗ_symm_apply (f : BWord α b → R) :
    (coeffEquivₗ S).symm f = ofFn f := rfl

def coeffₗ (l : List α) : Series R α b →ₗ[S] R where
  toFun f := f l
  map_add' _ _ := add_apply ..
  map_smul' _ _ := smul_apply ..

@[simp] theorem coeffₗ_apply (l : List α) (f : Series R α b) : coeffₗ S l f = f l := rfl

instance [Finite α] [Module.Finite S R] : Module.Finite S (TWords R α n) :=
  Module.Finite.equiv (coeffEquivₗ S).symm

end

theorem W_of_length_gt [Semiring R] (hl : n < l.length) :
    W l = (0 : TWords R α n) := W_long (by simpa using hl)

theorem apply_of_length_gt [Zero R] (f : TWords R α n) (hl : n < l.length) :
    f l = 0 := apply_long _ (by simpa using hl)

section
variable [Semiring R] [Finite α]

/-- Basis of words. -/
def basis (R α : Type*) [Semiring R] [Finite α] (n : ℕ) :
    Module.Basis (Word α n) R (TWords R α n) :=
  Module.Basis.ofEquivFun (coeffEquivₗ R)

instance : Module.Free R (TWords R α n) := Module.Free.of_basis (basis R α n)

@[simp] theorem basis_repr (f : TWords R α n) (w : Word α n) :
    (basis R α n).repr f w = f w := by
  simp [basis, Module.Basis.ofEquivFun_repr_apply]

@[simp] theorem basis_equivFun :
    (basis R α n).equivFun = coeffEquivₗ R := Module.Basis.equivFun_ofEquivFun _

@[simp] theorem basis_apply (w : Word α n) :
    basis R α n w = W w := by
  classical
  apply (basis R α n).ext_elem
  intro q
  rw [Module.Basis.repr_self_apply, basis_repr, W_apply]
  simp [BWord.ext_iff]

theorem sum_W (f : TWords R α n) :
    ∑ w : Word α n, f w • W w = f := by
  simpa using (basis R α n).sum_repr f

@[elab_as_elim]
theorem induction {P : TWords R α n → Prop}
    (zero : P 0) (add : ∀ f g, P f → P g → P (f+g))
    (smul : ∀ (r : R) f, P f → P (r • f))
    (word : ∀ (l : List α), l.length ≤ n → P (W l))
    (f : TWords R α n) : P f := by
  rw [← sum_W f]
  exact Finset.sum_induction _ _ add zero (fun w _ => smul _ _ (word _ w.isLe))

variable {M : Type*} [AddCommMonoid M] [Module R M]

theorem linear_ext {f g : TWords R α n →ₗ[R] M}
    (h : ∀ (l : List α), l.length ≤ n → f (W l) = g (W l)) : f = g :=
  (basis R α n).ext fun w => by rw [basis_apply]; exact h _ w.isLe

/-- Specify a linear map via the finite word basis. -/
def constr (x : Word α n → M) : TWords R α n →ₗ[R] M :=
  (basis R α n).constr ℕ x

@[simp] theorem constr_W (x : Word α n → M) (hl : l.length ≤ n) :
    (constr x : TWords R α n →ₗ[R] M) (W l) = x ⟨l, hl⟩ := by
  simpa [constr] using (basis R α n).constr_basis ℕ x ⟨l, hl⟩

theorem constr_apply (x : Word α n → M) (f : TWords R α n) :
    constr x f = ∑ w : Word α n, f w • x w := by
  simp [constr]

end

section
variable [CommSemiring R] [Finite α] [Semiring S] [Algebra R S]

theorem alg_ext {f g : TWords R α n →ₐ[R] S}
    (h : ∀ a, f (X a) = g (X a)) : f = g := by
  apply AlgHom.toLinearMap_injective
  refine linear_ext fun l hl => ?_
  clear hl
  change f (W l) = g (W l)
  induction l with
  | nil => simp
  | cons a l ih => rw [W_cons, map_mul, map_mul, h, ih]

variable (x : α → S) (hx : ∀ (l : List α), n < l.length → (l.map x).prod = 0)
include hx

private theorem eval_aux (l : List α) :
    constr (fun w => (w.val.map x).prod) (W l : TWords R α n) = (l.map x).prod := by
  by_cases h : l.length ≤ n
  · rw [constr_W _ h]
  · rw [W_of_length_gt (Nat.lt_of_not_ge h), map_zero, hx _ (Nat.lt_of_not_ge h)]

/-- Universal property of the truncated algebra. -/
def eval : TWords R α n →ₐ[R] S :=
  .ofLinearMap (constr (fun w => (w.val.map x).prod))
    (by rw [← W_nil, eval_aux x hx]; rfl)
    (by
      intro f g
      induction f using Series.induction with
      | zero => simp
      | add _ _ i j => rw [add_mul, map_add, map_add, add_mul, i, j]
      | smul _ _ i => rw [smul_mul_assoc, map_smul, map_smul, smul_mul_assoc, i]
      | word l _ =>
        induction g using Series.induction with
        | zero => simp
        | add _ _ i j => rw [mul_add, map_add, map_add, mul_add, i, j]
        | smul _ _ i => rw [mul_smul_comm, map_smul, map_smul, mul_smul_comm, i]
        | word _ _ => simp only [W_mul_W, eval_aux x hx, List.map_append, List.prod_append])

@[simp] theorem eval_W (l : List α) :
    eval x hx (W l : TWords R α n) = (l.map x).prod := eval_aux x hx l

@[simp] theorem eval_X (a : α) :
    eval x hx (X a : TWords R α n) = x a := by simp [X]

theorem eval_apply (f : TWords R α n) :
    eval x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := constr_apply _ _

end

/-! ## Filtration by word length -/

/-- All terms of length less than n vanish. -/
def OrderGE [Zero R] (f : Series R α b) (n : ℕ) : Prop :=
  ∀ l : List α, l.length < n → f l = 0

section
variable [Zero R] {f : Series R α b}

@[simp] theorem orderGE_zero (f : Series R α b) : f.OrderGE 0 :=
  fun _ h => (Nat.not_lt_zero _ h).elim

theorem OrderGE.mono (hf : f.OrderGE n) (hm : m ≤ n) : f.OrderGE m :=
  fun l hl => hf l (hl.trans_le hm)

@[simp] theorem OrderGE.zero (n : ℕ) : (0 : Series R α b).OrderGE n :=
  fun _ _ => zero_apply _

theorem OrderGE.eq_zero (hf : f.OrderGE n) (h : ¬ b.Allows n) : f = 0 :=
  ext fun l hl => by rw [hf l (lt_of_not_ge (fun hle => h (hl.mono hle))), zero_apply]

@[simp] theorem orderGE_succ_iff (f : TWords R α n) : f.OrderGE (n+1) ↔ f = 0 :=
  ⟨fun h => h.eq_zero (by simp), by rintro rfl; simp⟩

theorem orderGE_one_nil : f.OrderGE 1 ↔ f [] = 0 := by
  simp [OrderGE]

end

@[simp] theorem orderGE_one [CommSemiring R] {f : Series R α b} :
    f.OrderGE 1 ↔ aug f = 0 := orderGE_one_nil

namespace OrderGE

variable {f g : Series R α b}

theorem add [AddZeroClass R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f+g).OrderGE n := fun l hl => by rw [add_apply, hf _ hl, hg _ hl, add_zero]

theorem neg [AddGroup R] (hf : f.OrderGE n) :
    (-f).OrderGE n := fun l hl => by rw [neg_apply, hf _ hl, neg_zero]

theorem sub [AddGroup R] (hf : f.OrderGE n) (hg : g.OrderGE n) :
    (f-g).OrderGE n := fun l hl => by rw [sub_apply, hf _ hl, hg _ hl, sub_zero]

theorem sum [AddCommMonoid R] {ι : Type*} {s : Finset ι} {f : ι → Series R α b}
    (h : ∀ i ∈ s, (f i).OrderGE n) : (∑ i ∈ s, f i).OrderGE n := by
  intro l hl
  rw [sum_apply]
  exact Finset.sum_eq_zero fun i hi => h i hi _ hl

theorem smul [Zero R] [SMulZeroClass S R] (hf : f.OrderGE n) (s : S) :
    (s • f).OrderGE n := fun l hl => by rw [smul_apply, hf _ hl, smul_zero]

variable [Semiring R]

theorem mul (hf : f.OrderGE m) (hg : g.OrderGE n) :
    (f*g).OrderGE (m+n) := by
  intro l hl
  by_cases h : b.Allows l.length
  · rw [mul_apply _ _ h]
    refine Finset.sum_eq_zero fun p hp => ?_
    by_cases hm : p.1.length < m
    · rw [hf _ hm, zero_mul]
    · rw [hg _ (by have := split_lengths hp; omega), mul_zero]
  · exact apply_long _ h

theorem mul_right (hf : f.OrderGE n) (g : Series R α b) :
    (f*g).OrderGE n := hf.mul (orderGE_zero _)

theorem mul_left (hg : g.OrderGE n) (f : Series R α b) :
    (f*g).OrderGE n := by simpa using (orderGE_zero f).mul hg

theorem pow (hf : f.OrderGE m) (n : ℕ) : (f^n).OrderGE (m*n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hf

theorem map [Semiring S] (hf : f.OrderGE n) (φ : R →+* S) :
    (map φ f).OrderGE n := fun l hl => by rw [map_apply, hf _ hl, map_zero]

end OrderGE

section
variable [Semiring R]

@[simp] theorem orderGE_W (l : List α) : (W l : Series R α b).OrderGE l.length := by
  classical
  intro q hq
  have : l ≠ q := by rintro rfl; exact lt_irrefl _ hq
  simp [this]

theorem orderGE_X (a : α) : (X a : Series R α b).OrderGE 1 := orderGE_W [a]

end

section
variable [CommSemiring R]

theorem OrderGE.trunc {f : Series R α b} (hf : f.OrderGE n) (h : c ≤ b) :
    (trunc h f).OrderGE n := by
  intro l hl
  by_cases h' : c.Allows l.length
  · rw [trunc_apply _ _ h', hf _ hl]
  · exact apply_long _ h'

theorem trunc_eq_zero (h : Bound.fin n ≤ b) {f : Series R α b} :
    trunc h f = 0 ↔ f.OrderGE (n+1) := by
  constructor
  · intro hf l hl
    have hm : (Bound.fin n).Allows l.length := Nat.lt_succ_iff.mp hl
    rw [← trunc_apply h f hm, hf, zero_apply]
  · intro hf
    exact (hf.trunc h).eq_zero (by simp)

theorem orderGE_pow {f : Series R α b} (hf : aug f = 0) (n : ℕ) :
    (f^n).OrderGE n := by simpa using (orderGE_one.mpr hf).pow n

theorem pow_eq_zero {f : TWords R α n} (hf : aug f = 0) :
    f^(n+1) = 0 := (orderGE_succ_iff _).mp (orderGE_pow hf _)

theorem orderGE_prod {x : β → Series R α b} (hx : ∀ i, aug (x i) = 0) (l : List β) :
    (l.map x).prod.OrderGE l.length := by
  induction l with
  | nil => simp
  | cons i l ih =>
    rw [List.map_cons, List.prod_cons, List.length_cons, add_comm]
    exact (orderGE_one.mpr (hx i)).mul ih

theorem prod_eq_zero {x : β → TWords R α n} (hx : ∀ i, aug (x i) = 0)
    (l : List β) (hl : n < l.length) : (l.map x).prod = 0 :=
  (orderGE_prod hx l).eq_zero (by simpa)

end

/-! ## Splitting off a first letter -/

section
variable [Semiring R] [DecidableEq α]

theorem X_mul_apply_cons (a a' : α) (f : Series R α b)
    (hl : b.Allows (a' :: l).length) :
    (X a * f : Series R α b) (a' :: l) = if a = a' then f l else 0 := by
  have hb : b.Allows 1 := hl.mono (by simp)
  rw [mul_apply _ _ hl, sum_splits_cons, X_apply_nil, zero_mul, zero_add]
  rw [Finset.sum_eq_single_of_mem ([],l) (by simp)]
  · by_cases ha : a = a' <;> simp [ha, hb]
  · rintro ⟨_|_, q⟩ hp hne
    · simp at hp; subst q; contradiction
    · simp

end

section
variable [CommSemiring R]

/-- Remove a first letter. -/
def tail (a : α) : Series R α b →ₗ[R] Series R α b where
  toFun f := of (fun l => f (a :: l))
  map_add' _ _ := by ext _ h; simp [h]
  map_smul' _ _ := by ext _ h; simp [h]

@[simp] theorem tail_apply (a : α) (f : Series R α b) (l : List α) :
    tail a f l = f (a :: l) := by
  by_cases h : b.Allows l.length
  · exact of_apply (fun l => f (a :: l)) h
  · rw [apply_long _ h, apply_long _ (fun h' => h (h'.mono (by simp)))]

theorem OrderGE.tail {f : Series R α b} (hf : f.OrderGE (n+1)) (a : α) :
    (tail a f).OrderGE n := fun l hl => by rw [tail_apply, hf _ (by simpa)]

theorem split_tail [Fintype α] (f : Series R α b) :
    const (aug f) + ∑ a : α, X a * tail a f = f := by
  classical
  ext l hl
  cases l with
  | nil => simp [aug_apply]
  | cons _ _ => simp [X_mul_apply_cons _ _ _ hl]

end

/-! ## Automatic continuity and extensionality -/

section
variable [CommSemiring R] [CommSemiring S] [Finite α]

theorem OrderGE.hom (φ : Series R α b →+* Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := by
  let := Fintype.ofFinite α
  induction n generalizing f with
  | zero => exact orderGE_zero _
  | succ n ih =>
    have hz : aug f = 0 := hf [] (by simp)
    rw [← split_tail f, hz, const_zero, zero_add, map_sum]
    refine OrderGE.sum fun i _ => ?_
    rw [map_mul, Nat.add_comm]
    exact (orderGE_one.mpr (hx i)).mul (ih (hf.tail i))

theorem ring_ext_aug {φ ψ : Series R α b →+* Series S β c}
    (hC : ∀ r, φ (const r) = ψ (const r)) (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ := by
  let := Fintype.ofFinite α
  suffices hm : ∀ n (f : Series R α b) (l : List β), l.length < n → φ f l = ψ f l from
    RingHom.ext fun f => ext fun l _ => hm _ f l (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro f l hl
    by_cases hc : c.Allows l.length
    · rw [← split_tail f, map_add, map_add, hC, map_sum, map_sum, add_apply, add_apply,
          sum_apply, sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, ← hX, mul_apply _ _ hc, mul_apply _ _ hc]
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hp0 : p.1 = []
      · rw [hp0, ← aug_apply, h, zero_mul, zero_mul]
      · have : p.2.length < n := by
          have hne : 0 < p.1.length := Nat.pos_of_ne_zero (by simpa)
          have := split_lengths hp
          omega
        rw [ih _ _ this]
    · rw [apply_long _ hc, apply_long _ hc]

variable [Algebra R S]

omit [Finite α] in
theorem alg_const (φ : Series R α b →ₐ[R] Series S β c) (r : R) :
    φ (const r) = const (algebraMap R S r) :=
  φ.commutes r

theorem alg_ext_aug {φ ψ : Series R α b →ₐ[R] Series S β c}
    (hX : ∀ i, φ (X i) = ψ (X i))
    (h : ∀ i, aug (φ (X i)) = 0) : φ = ψ :=
  AlgHom.coe_ringHom_injective <|
    ring_ext_aug (fun r => (alg_const φ r).trans (alg_const ψ r).symm) hX h

theorem OrderGE.alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0)
    {f : Series R α b} (hf : f.OrderGE n) : (φ f).OrderGE n := hf.hom φ.toRingHom hx

theorem aug_alg (φ : Series R α b →ₐ[R] Series S β c)
    (hx : ∀ i, aug (φ (X i)) = 0) (f : Series R α b) :
    aug (φ f) = algebraMap R S (aug f) := by
  let := Fintype.ofFinite α
  have hc (s : S) : aug (const s : Series S β c) = s := const_apply_nil _
  conv_lhs => rw [← split_tail f]
  simp [hx, alg_const, hc]

end

/-! ## Substitution -/

section
variable [CommSemiring R] [Semiring S] [Algebra R S]
variable (f : ∀ n, Bound.fin n ≤ b → S →ₐ[R] TWords R α n)
  (hf : ∀ m n (g : Bound.fin m ≤ .fin n) (h : Bound.fin n ≤ b) (s : S),
    trunc g (f n h s) = f m (g.trans h) s)
include hf

/-- Assemble an algebra homomorphism from compatible truncations. -/
def ofTruncAlg : S →ₐ[R] Series R α b where
  toFun s := ofTrunc (fun n h => f n h s)
  map_zero' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_zero, map_zero])
  map_one' := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), map_one, map_one])
  map_add' s t := trunc_ext (by
    intro n h
    rw [map_add, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_add] <;>
      exact fun _ _ _ _ => hf ..)
  map_mul' s t := trunc_ext (by
    intro n h
    rw [map_mul, trunc_ofTrunc, trunc_ofTrunc, trunc_ofTrunc, map_mul] <;>
      exact fun _ _ _ _ => hf ..)
  commutes' r := trunc_ext (by
    intro n h
    rw [trunc_ofTrunc _ (fun _ _ _ _ => hf ..), AlgHom.commutes, AlgHom.commutes])

theorem trunc_ofTruncAlg (n : ℕ) (h : Bound.fin n ≤ b) (s : S) :
    trunc h (ofTruncAlg f hf s) = f n h s :=
  trunc_ofTrunc (fun n h => f n h s) (fun _ _ _ _ => hf ..) n h

end

section
variable [CommSemiring R] [Finite α]
variable (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
include hx

/-- Simultaneous substitution of series with zero augmentation for letters. -/
def subst : Series R α b →ₐ[R] Series R β b :=
  ofTruncAlg
    (fun n h => (eval (fun i => trunc h (x i)) (prod_eq_zero (by simp [hx]))).comp (trunc h))
    (by
      intro m n g h f
      rw [← AlgHom.comp_apply]
      apply DFunLike.congr_fun
      apply alg_ext_aug
      · simp
      · simp [hx])

@[simp] theorem subst_X (i : α) : subst x hx (X i) = x i := by
  refine trunc_ext fun n h => ?_
  rw [subst, trunc_ofTruncAlg, AlgHom.comp_apply, trunc_X, eval_X]

@[simp] theorem aug_subst (f : Series R α b) : aug (subst x hx f) = aug f :=
  aug_alg _ (by simp [hx]) _

@[simp] theorem subst_const (r : R) : subst x hx (const r) = const r := alg_const _ _

@[simp] theorem subst_W (l : List α) : subst x hx (W l) = (l.map x).prod := by
  induction l with
  | nil => simp
  | cons _ _ ih => rw [W_cons, map_mul, subst_X, ih, List.map_cons, List.prod_cons]

theorem OrderGE.subst {f : Series R α b} (hf : f.OrderGE n) :
    (subst x hx f).OrderGE n := hf.alg _ (by simp [hx])

theorem trunc_subst (h : c ≤ b) (f : Series R α b) :
    trunc h (subst x hx f) =
      subst (fun i => trunc h (x i)) (by simp [hx]) (trunc h f) := by
  simp only [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]

theorem subst_subst [Finite β] (y : β → Series R γ b) (hy : ∀ i, aug (y i) = 0)
    (f : Series R α b) :
    subst y hy (subst x hx f) = subst (fun i => subst y hy (x i)) (by simp [hx]) f := by
  rw [← AlgHom.comp_apply]
  apply DFunLike.congr_fun
  apply alg_ext_aug
  · simp
  · simp [hx]

theorem map_subst [CommSemiring S] (φ : R →+* S) (f : Series R α b) :
    map φ (subst x hx f) =
      subst (fun i => map φ (x i)) (by simp [hx]) (map φ f) := by
  let y := fun i => map φ (x i)
  have hy : ∀ i, aug (y i) = 0 := by simp [y, hx]
  suffices h : (map φ).comp (subst x hx).toRingHom =
      (subst y hy).toRingHom.comp (map φ) from DFunLike.congr_fun h f
  apply ring_ext_aug
  · simp
  · simp [y]
  · simp [hx]

omit hx in
@[simp] theorem subst_id (f : Series R α b) :
    subst X aug_X f = f :=
  DFunLike.congr_fun (g := AlgHom.id R _) (alg_ext_aug (by simp) (by simp)) f

end

section
variable [CommSemiring R] [Finite α]

theorem subst_fin (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0) :
    subst x hx = eval x (prod_eq_zero hx) := alg_ext (by simp)

theorem subst_fin_apply (x : α → TWords R β n) (hx : ∀ i, aug (x i) = 0)
    (f : TWords R α n) :
    subst x hx f = ∑ w : Word α n, f w • (w.val.map x).prod := by
  rw [subst_fin, eval_apply]

theorem subst_apply (x : α → Series R β b) (hx : ∀ i, aug (x i) = 0)
    (f : Series R α b) (l : List β) :
    subst x hx f l = ∑ w : Word α l.length, f w • (w.val.map x).prod l := by
  by_cases hl : b.Allows l.length
  · have h := Bound.fin_le.mpr hl
    have h' : (Bound.fin l.length).Allows l.length := le_rfl
    rw [← trunc_apply h _ h', trunc_subst, subst_fin_apply, sum_apply]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [smul_apply, trunc_apply _ _ w.isLe, ← trunc_apply h (w.val.map x).prod h',
        map_list_prod, List.map_map, Function.comp_def]
  · simp [apply_long _ hl]

end

/-! ## Units -/

/-- Invertible elements commute with homomorphisms as regards inversion. -/
theorem map_ring_inverse {M N F : Type*} [MonoidWithZero M] [MonoidWithZero N]
    [FunLike F M N] [MonoidHomClass F M N] (φ : F) {x : M} (h : IsUnit x) :
    φ (Ring.inverse x) = Ring.inverse (φ x) :=
  left_inv_eq_right_inv (by rw [← map_mul, Ring.inverse_mul_cancel _ h, map_one])
    (Ring.mul_inverse_cancel _ (h.map φ))

variable [CommRing R]

private theorem geom {f : TWords R α n} (hf : aug f = 1) :
    let g := ∑ i ∈ Finset.range (n+1), (1 - f)^i
    f * g = 1 ∧ g * f = 1 := by
  have hz : (1-f)^(n+1) = 0 := pow_eq_zero (by simp [hf])
  constructor
  · simpa [hz] using mul_neg_geom_sum (1-f) (n+1)
  · simpa [hz] using geom_sum_mul_neg (1-f) (n+1)

private theorem unit_fin {f : TWords R α n} (hf : aug f = 1) : IsUnit f :=
  isUnit_iff_exists.mpr ⟨_, geom hf⟩

theorem isUnit_of_aug_one {f : Series R α b} (hf : aug f = 1) : IsUnit f := by
  let g := ofTrunc (fun _ h => Ring.inverse (trunc h f))
  have hu (n) (h : Bound.fin n ≤ b) : IsUnit (trunc h f) := unit_fin (by simp [hf])
  have hg (n) (h : Bound.fin n ≤ b) : trunc h g = Ring.inverse (trunc h f) :=
    trunc_ofTrunc _ (fun _ _ _ _ => by rw [map_ring_inverse _ (hu ..), trunc_trunc]) n h
  refine isUnit_iff_exists.mpr ⟨g, trunc_ext fun n h => ?_, trunc_ext fun n h => ?_⟩
  · rw [map_mul, map_one, hg, Ring.mul_inverse_cancel _ (hu n h)]
  · rw [map_mul, map_one, hg, Ring.inverse_mul_cancel _ (hu n h)]

theorem isUnit_iff {f : Series R α b} : IsUnit f ↔ IsUnit (aug f) := by
  refine ⟨fun h => h.map aug, ?_⟩
  rintro ⟨u, hu⟩
  have h : aug (C (↑(u⁻¹ : Rˣ) : R) * f) = 1 := by
    rw [map_mul, ← hu]
    rw [show aug (C (↑(u⁻¹ : Rˣ) : R) : Series R α b) = _ from const_apply_nil _]
    exact Units.inv_mul u
  simpa [← mul_assoc, ← map_mul] using
    (u.isUnit.map C).mul (isUnit_of_aug_one h)

theorem inverse_eq_sum {f : TWords R α n} (hf : aug f = 1) :
    Ring.inverse f = ∑ i ∈ Finset.range (n+1), (1-f)^i :=
  left_inv_eq_right_inv (Ring.inverse_mul_cancel _ (isUnit_of_aug_one hf)) (geom hf).1

@[simp] theorem aug_inverse (f : Series R α b) :
    aug (Ring.inverse f) = Ring.inverse (aug f) := by
  by_cases h : IsUnit f
  · exact map_ring_inverse _ h
  · rw [Ring.inverse_non_unit _ h, Ring.inverse_non_unit _ (mt isUnit_iff.mpr h), map_zero]

@[simp] theorem trunc_inverse (h : c ≤ b) (f : Series R α b) :
    trunc h (Ring.inverse f) = Ring.inverse (trunc h f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (trunc h f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

@[simp] theorem subst_inverse [Finite α] (x : α → Series R β b)
    (hx : ∀ i, aug (x i) = 0) (f : Series R α b) :
    subst x hx (Ring.inverse f) = Ring.inverse (subst x hx f) := by
  by_cases hu : IsUnit f
  · exact map_ring_inverse _ hu
  · have hu' : ¬ IsUnit (subst x hx f) := by simpa [isUnit_iff] using hu
    rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', map_zero]

/-- Group of series with augmentation one. -/
def principal (R α : Type*) [CommRing R] (b : Bound) : Submonoid (Series R α b) where
  carrier := {f | aug f = 1}
  one_mem' := map_one aug
  mul_mem' := by simp +contextual

@[simp] theorem mem_principal {f : Series R α b} :
    f ∈ principal R α b ↔ aug f = 1 := Iff.rfl

@[simp] theorem aug_principal (f : principal R α b) : aug (f : Series R α b) = 1 := f.property

instance : Group (principal R α b) where
  inv f := ⟨Ring.inverse f.val, by simp [Ring.inverse_one]⟩
  inv_mul_cancel f := Subtype.ext (Ring.inverse_mul_cancel _ (isUnit_of_aug_one f.property))

@[simp] theorem coe_principal_inv (f : principal R α b) :
    ((f⁻¹ : principal R α b) : Series R α b) = Ring.inverse f.val := rfl

end Series

end OAI.NumberTheory.Transcendence.Curves
