module

import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Int.LeastGreatest
public import OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne.Linear

/-!
# Digit lifting and the filtration on a standard block

We interleave the digit strings of the entries: digit `m` at index `j` has
position `den * m + num * j`. Frobenius translates positions by `num`;
hence any monomial (scalar times a power of Frobenius) shifts the filtration
by an explicitly known integer, and acts on the corresponding graded lines
by a monomial function.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne

open Function

def BoundedLeft {k : Type} [Zero k] (d : ℤ → k) : Prop :=
  ∃ n, ∀ i < n, d i = 0

structure Digits (A k : Type) [AddCommGroup A] [AddCommGroup k] where
  digit : A → ℤ → k
  bounded : ∀ x, BoundedLeft (digit x)
  realize (d : ℤ → k) : BoundedLeft d → ∃ x, digit x = d
  inj : Injective digit
  zero : ∀ n, digit 0 n = 0
  sub {x y n} : (∀ i < n, digit (x-y) i = 0) ↔ (∀ i < n, digit x i = digit y i)
  add {x y n} : (∀ i < n, digit x i = 0) → (∀ i < n, digit y i = 0) →
    digit (x+y) n = digit x n + digit y n

namespace Digits

section

variable {A k : Type} [AddCommGroup A] [AddCommGroup k] (D : Digits A k)

/-- The leading digit at position `n` (allowed to vanish). -/
def Lead (x : A) (n : ℤ) (u : k) : Prop :=
  (∀ i < n, D.digit x i = 0) ∧ D.digit x n = u
variable {D} {x y : A} {m n : ℤ} {u v : k}

lemma Lead.lower (h : D.Lead x n u) (hm : m < n) : D.Lead x m 0 :=
  ⟨fun _ i => h.1 _ (i.trans hm), h.1 _ hm⟩

lemma lead_iff :
    D.Lead x n u ↔ ∀ i ≤ n, D.digit x i = if i = n then u else 0 := by
  refine ⟨fun h i hi => ?_, fun h => ⟨fun i hi => (h i hi.le).trans (ite_eq_right hi.ne),
    (h n le_rfl).trans (ite_eq_left rfl)⟩⟩
  rcases hi.eq_or_lt with rfl | lt
  · simpa using h.2
  · simpa [lt.ne] using h.1 _ lt

lemma Lead.add (hx : D.Lead x n u) (hy : D.Lead y n v) : D.Lead (x+y) n (u+v) :=
  ⟨fun i hi => (D.add (hx.lower hi).1 (hy.lower hi).1).trans (by rw [hx.1 i hi, hy.1 i hi, add_zero]),
   (D.add hx.1 hy.1).trans (by rw [hx.2, hy.2])⟩

lemma Lead.ne_zero (h : D.Lead x n u) (hne : u ≠ 0) : x ≠ 0 := fun he =>
  hne (h.2.symm.trans (by rw [he, D.zero]))

variable (D)

lemma lead_zero (n) : D.Lead 0 n 0 := ⟨fun i _ => D.zero i, D.zero n⟩

lemma lift (n u) : ∃ x, D.Lead x n u := by
  obtain ⟨x, hx⟩ := D.realize (fun i => if i = n then u else 0) ⟨n, fun _ hi => ite_eq_right hi.ne⟩
  exact ⟨_, lead_iff.mpr fun i _ => congrFun hx i⟩

lemma nonzero_lead (hx : x ≠ 0) : ∃ n u, D.Lead x n u ∧ u ≠ 0 := by
  obtain ⟨b, hb⟩ := D.bounded x
  have h : ∃ i, D.digit x i ≠ 0 := by
    by_contra! h
    exact hx (D.inj (funext fun i => (h i).trans (D.zero i).symm))
  obtain ⟨n, hn, min⟩ := Int.exists_least_of_bdd
    ⟨b, fun i h => le_of_not_gt fun hi => h (hb i hi)⟩ h
  exact ⟨_, _, ⟨fun i hi => of_not_not fun h => hi.not_ge (min i h), rfl⟩, hn⟩

lemma complete {z : ℕ → A} (hz : ∀ s : ℕ, ∀ i < n+s, D.digit (z (s+1) - z s) i = 0) :
    ∃ x, ∀ s : ℕ, ∀ i < n+s, D.digit x i = D.digit (z s) i := by
  let d i := D.digit (z (i+1-n).toNat) i
  have h (s : ℕ) (i : ℤ) (hi : i < n+s) : d i = D.digit (z s) i := by
    have hle : (i+1-n).toNat ≤ s := by omega
    induction s, hle using Nat.le_induction with
    | base => rfl
    | succ s h ih => exact (ih (by omega)).trans (D.sub.mp (hz s) i (by omega)).symm
  obtain ⟨b, hb⟩ := D.bounded (z 0)
  obtain ⟨x, hx⟩ := D.realize d
    ⟨min b n, fun i hi => (h 0 i (by omega)).trans (hb i (by omega))⟩
  exact ⟨x, by rw [hx]; exact h⟩

/-- Lift through an additive map acting surjectively on each graded piece. -/
lemma hensel (T : A →+ A) (m : ℤ) (g : k → k)
    (hg : ∀ {x n u}, D.Lead x n u → D.Lead (T x) (m+n) (g u)) (hs : Surjective g)
    (hy : D.Lead y (m+n) (g u)) :
    ∃ x, T x = y ∧ D.Lead x n u := by
  choose c hc using hs
  choose b hb using D.lift
  -- Given residual `r` and current precision `i`, choose a correction.
  let corr (r : A) (i : ℤ) := b i (c (D.digit r (m+i)))
  let z : ℕ → A := Nat.rec (b n u) (fun s w => w + corr (y-T w) (n+1+s))
  have err (s : ℕ) : ∀ i < m + (n+1+s), D.digit (y - T (z s)) i = 0 := by
    induction s with
    | zero =>
      apply D.sub.mpr
      intro i hi
      change _ = D.digit (T (b n u)) i
      rw [lead_iff.mp hy i (by omega), lead_iff.mp (hg (hb n u)) i (by omega)]
    | succ s ih =>
      rw [show z (s+1) = z s + corr _ _ from rfl, map_add, ← sub_sub]
      have hr : D.Lead (y - T (z s)) (m + (n+1+s)) _ := ⟨ih, rfl⟩
      unfold corr
      apply D.sub.mpr
      intro i hi
      rw [lead_iff.mp hr i (by omega), lead_iff.mp (hg (hb _ _)) i (by omega), hc]
  obtain ⟨x, hx⟩ := D.complete (z := z) (n := n+1) (by
    intro s
    rw [show z (s+1) = z s + corr _ _ from rfl, add_sub_cancel_left]
    exact (hb _ _).1)
  refine ⟨x, D.inj (funext fun i => ?_), lead_iff.mpr fun i hi =>
    (hx 0 i (by omega)).trans (lead_iff.mp (hb n u) i hi)⟩
  let s := (i - m - n).toNat
  have hi : i < m + (n+1+s) := by unfold s; omega
  have h : D.Lead (x - z s) (n+1+s) _ := ⟨D.sub.mpr (hx s), rfl⟩
  have h' := hg h
  rw [map_sub] at h'
  exact (D.sub.mp h'.1 i hi).trans (D.sub.mp (err s) i hi).symm

end

variable (q : ℚ)

/-- Weight of digit `m` at index `j`. -/
def pos (j : Fin q.den) (m : ℤ) : ℤ :=
  q.num * j.val + q.den * m

lemma den_pos : (0:ℤ) < q.den := by exact_mod_cast q.den_pos

lemma pos_strict (j) : StrictMono (pos q j) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_left h (den_pos q)) _

lemma pos_inj {i j m n} (h : pos q i m = pos q j n) : i = j ∧ m = n := by
  suffices i = j from ⟨this, by subst j; exact (pos_strict q i).injective h⟩
  have hd : (q.den : ℤ) ∣ (i.val : ℤ) - j.val := by
    apply q.isCoprime_num_den.symm.dvd_of_dvd_mul_left
    refine ⟨n-m, ?_⟩
    unfold pos at h
    linear_combination h
  by_contra hn
  rcases lt_or_gt_of_ne hn with hlt | hlt
  · have := Int.le_of_dvd (by omega) (dvd_neg.mpr hd)
    omega
  · have := Int.le_of_dvd (by omega) hd
    omega

lemma exists_pos (n : ℤ) : ∃ j m, pos q j m = n := by
  obtain ⟨a, b, h⟩ := q.isCoprime_num_den
  have hp := Int.emod_nonneg (a*n) (den_pos q).ne'
  have hl := Int.emod_lt_of_pos (a*n) (den_pos q)
  refine ⟨⟨_, show (a*n % (q.den : ℤ)).toNat < q.den by omega⟩,
    b*n + q.num * ((a*n) / q.den), ?_⟩
  rw [pos, Fin.val_mk, Int.toNat_of_nonneg hp]
  linear_combination n*h + q.num * Int.emod_add_mul_ediv (a*n) q.den

variable {A k : Type} [AddCommGroup A] [AddCommGroup k] (D : Digits A k)

def interleave (x : Fin q.den → A) (n : ℤ) : k :=
  D.digit (x (exists_pos q n).choose) (exists_pos q n).choose_spec.choose

lemma interleave_pos (x j m) : D.interleave q x (pos q j m) = D.digit (x j) m := by
  obtain ⟨hj, hm⟩ := pos_inj q (exists_pos q (pos q j m)).choose_spec.choose_spec
  rw [interleave, hm, hj]

def block : Digits (Fin q.den → A) k where
  digit := D.interleave q
  bounded x := by
    choose b hb using fun j => D.bounded (x j)
    obtain ⟨i, _, hi⟩ := Finset.univ.exists_min_image (fun j => pos q j (b j)) Finset.univ_nonempty
    refine ⟨_, fun n (hn : n < pos q i (b i)) => ?_⟩
    obtain ⟨j, m, rfl⟩ := exists_pos q n
    rw [interleave_pos]
    exact hb j m ((pos_strict q j).lt_iff_lt.mp (hn.trans_le (hi j (Finset.mem_univ _))))
  realize d hd := by
    obtain ⟨b, hb⟩ := hd
    have h (j) : BoundedLeft (fun m => d (pos q j m)) := by
      refine ⟨(b - q.num * j.val) / q.den, fun m hm => hb _ ((pos_strict q j hm).trans_le ?_)⟩
      rw [pos, ← le_sub_iff_add_le', mul_comm]
      exact Int.ediv_mul_le _ (den_pos q).ne'
    choose x hx using fun j => D.realize _ (h j)
    refine ⟨x, funext fun n => ?_⟩
    obtain ⟨j, m, rfl⟩ := exists_pos q n
    rw [interleave_pos, hx]
  inj := by
    intro x y h
    refine funext fun j => D.inj (funext fun m => ?_)
    rw [← D.interleave_pos, ← D.interleave_pos, h]
  zero _ := D.zero _
  sub {x y n} := by
    constructor
    · intro h i hi
      obtain ⟨j, m, rfl⟩ := exists_pos q i
      rw [interleave_pos, interleave_pos]
      refine D.sub.mp ?_ m (lt_add_one m)
      intro a ha
      rw [← Pi.sub_apply, ← interleave_pos]
      exact h _ (((pos_strict q j).monotone (by omega : a ≤ m)).trans_lt hi)
    · intro h i hi
      obtain ⟨j, m, rfl⟩ := exists_pos q i
      rw [interleave_pos, Pi.sub_apply]
      refine D.sub.mpr ?_ m (lt_add_one m)
      intro a ha
      rw [← interleave_pos, ← interleave_pos]
      exact h _ (((pos_strict q j).monotone (by omega : a ≤ m)).trans_lt hi)
  add {x y n} hx hy := by
    obtain ⟨j, m, rfl⟩ := exists_pos q n
    simp only [interleave_pos, Pi.add_apply]
    apply D.add
    · intro a ha; rw [← interleave_pos]; exact hx _ (pos_strict q j ha)
    · intro a ha; rw [← interleave_pos]; exact hy _ (pos_strict q j ha)

lemma block_pos (x j m) : (D.block q).digit x (pos q j m) = D.digit (x j) m :=
  D.interleave_pos q ..

end Digits

variable {K k : Type} [Field K] [Field k]
variable {σ : K →+* K} {p : K} {B : ℕ}

structure Data (k : Type) [Field k] (σ : K →+* K) (p : K) (B : ℕ) where
  D : Digits K k
  gt : 1 < B
  mul {x y i j u v} : D.Lead x i u → D.Lead y j v → D.Lead (x*y) (i+j) (u*v)
  zpow (t : ℤ) (x : K) (n : ℤ) : D.digit (p ^ t * x) n = D.digit x (n - t)
  frob (x : K) (n : ℤ) : D.digit (σ x) n = D.digit x n ^ B

namespace Data

open Digits

variable (W : Data k σ p B) {q : ℚ} {x : Fin q.den → K} {n : ℤ} {u : k}

lemma lead_smul {a : K} {i : ℤ} {r : k} (ha : W.D.Lead a i r)
    (hx : (W.D.block q).Lead x n u) :
    (W.D.block q).Lead (a • x) (q.den * i + n) (r*u) := by
  apply lead_iff.mpr
  intro l hl
  obtain ⟨j, m, rfl⟩ := exists_pos q l
  have h : pos q j m = q.den * i + pos q j (m-i) := by unfold pos; ring
  have hle : pos q j (m-i) ≤ n := by omega
  have hx' : W.D.Lead (x j) (m-i) _ :=
    ⟨fun a ha => by rw [← block_pos, hx.1 _ ((pos_strict q j ha).trans_le hle)], rfl⟩
  have hd := (W.mul ha hx').2
  rw [add_sub_cancel, ← block_pos _ _ x, lead_iff.mp hx _ hle] at hd
  rw [block_pos, Pi.smul_apply, smul_eq_mul, hd]
  split_ifs <;> first | rfl | exact mul_zero _ | omega

lemma digit_shift (l : ℤ) :
    (W.D.block q).digit (shift σ p q x) l = (W.D.block q).digit x (l-q.num) ^ B := by
  obtain ⟨j, m, rfl⟩ := exists_pos q l
  rw [block_pos, shift_apply]
  have step := cycle_step (j-1)
  rw [sub_add_cancel] at step
  rcases step with ⟨hj, h⟩ | ⟨hj, h⟩
  · have h' : ((j-1).val : ℤ) = q.den - (1:ℤ) := by omega
    have hpos : pos q j m - q.num = pos q (j-1) (m-q.num) := by
      unfold pos
      rw [h', hj, Fin.val_zero, Nat.cast_zero]
      ring
    rw [ite_eq_left hj, W.zpow, W.frob, hpos, block_pos]
  · have hpos : pos q j m - q.num = pos q (j-1) m := by
      unfold pos
      rw [← h, Nat.cast_add, Nat.cast_one]
      ring
    rw [ite_eq_right hj, one_mul, W.frob, hpos, block_pos]

lemma lead_iterate (hx : (W.D.block q).Lead x n u) (i : ℕ) :
    (W.D.block q).Lead ((shift σ p q)^[i] x) (q.num * i + n) (u ^ (B^i)) := by
  induction i with
  | zero => simpa
  | succ i ih =>
    rw [iterate_succ_apply', pow_succ, pow_mul, Nat.cast_succ, mul_add, mul_one]
    constructor
    · intro l hl
      rw [W.digit_shift, ih.1 _ (by omega), zero_pow ((zero_lt_one.trans W.gt).ne')]
    · rw [W.digit_shift, add_right_comm _ q.num, add_sub_cancel_right, ih.2]

end Data
end OAI.NumberTheory.Langlands.LatticeModifications.Dieudonne
