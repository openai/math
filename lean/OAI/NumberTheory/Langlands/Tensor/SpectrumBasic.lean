module

public import OAI.NumberTheory.Langlands.Tensor.SpectrumAPI
public import OAI.NumberTheory.Langlands.Tensor.Preorder
public import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Diag
import OAI.NumberTheory.Langlands.Tensor.Move

/-! # Semiring prices and comparisons -/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K]

theorem ordinary_rules : Comparisons.Rules (Ordinary (K := K)) where
  of_restricts := id
  trans h k := Test.Restricts.trans k h
  add h z := Test.Restricts.add_right h rfl z
  mul h z := Test.Restricts.mul_right h z
  relabel h f := Test.Restricts.relabel h f

theorem Price.MatrixLaw.respectsOrdinary {p : Price X K} (hp : p.MatrixLaw .trivial) :
    p.Respects Ordinary := by
  intro Y _ _ f x y h
  rw [Price.along_test, Price.along_test]
  exact hp.of_restricts (Test.Restricts.relabel h f)

namespace Comparisons.Rules

variable [Finite X] [Nonempty X] {R : Comparisons K} (hR : R.Rules)
  {x y z w : Test X K}

include hR

theorem refl (x : Test X K) : R x x := hR.of_restricts (.refl _)

theorem zero (x : Test X K) : R 0 x := by
  rw [← zero_add x]
  exact hR.of_restricts (.incl ..)

theorem one (hx : x ≠ 0) : R 1 x := hR.of_restricts (.to_unit hx)

theorem cast {m n : ℕ} (h : m ≤ n) : R (m : Test X K) (n : Test X K) :=
  hR.of_restricts (.cast_of_le h)

theorem mul_l (h : R x y) (z) : R (z*x) (z*y) := by
  rw [mul_comm, mul_comm z]
  exact hR.mul h z

theorem mul₂ (h : R x y) (k : R z w) : R (x*z) (y*w) :=
  hR.trans (hR.mul h z) (hR.mul_l k y)

theorem add_l (h : R x y) (z) : R (z+x) (z+y) := by
  rw [add_comm, add_comm z]
  exact hR.add h z

theorem add₂ (h : R x y) (k : R z w) : R (x+z) (y+w) :=
  hR.trans (hR.add h z) (hR.add_l k y)

theorem bit {m n : ℕ} (h : m ≤ n) : R (2^m : Test X K) (2^n : Test X K) := by
  simpa using hR.cast (Nat.pow_le_pow_right (by decide : 0 < 2) h) (X := X)

theorem one_bit (n : ℕ) : R (1 : Test X K) (2^n : Test X K) := by
  simpa using hR.bit (X := X) (Nat.zero_le n)

theorem bounded (x : Test X K) (hy : y ≠ 0) : ∃ k : ℕ, R x (2^k * y) := by
  obtain ⟨k,hk⟩ := x.exists_cast_restricts
  refine ⟨k,hR.trans (hR.of_restricts hk) ?_⟩
  rw [← mul_one (k : Test X K)]
  refine hR.mul₂ ?_ (hR.one hy)
  simpa using hR.cast (X := X) (show k < 2^k from Nat.lt_two_pow_self).le

end Comparisons.Rules

theorem Test.add_zero_iff [Finite X] [Nonempty X] {x y : Test X K} :
    x + y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨?_, by rintro ⟨rfl,rfl⟩; simp⟩
  induction x using ind
  induction y using ind
  simp only [mk_add, mk_eq_zero]
  exact fun h => ⟨funext fun a => congrFun h (.inl a), funext fun b => congrFun h (.inr b)⟩

theorem Test.two_ne [Finite X] [Nonempty X] : (2 : Test X K) ≠ 0 := by
  simp [one_add_one_eq_two.symm, add_zero_iff]

namespace Price

/-- Price read as real (for nonzero tests). -/
def amount (p : Price X K) (x : Test X K) : ℝ := (p x).unbotD 0

namespace WeakLaw

variable {p : Price X K} {τ} (hp : p.WeakLaw τ) {x y : Test X K}

include hp

theorem coe_amount (hx : x ≠ 0) : (↑(p.amount x) : WithBot ℝ) = p x := by
  obtain ⟨a,h⟩ := WithBot.ne_bot_iff_exists.mp (mt hp.bot.mp hx)
  rw [Price.amount, ← h]
  rfl

theorem amount_one : p.amount 1 = 0 := by rw [amount, hp.one]; rfl

theorem amount_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    p.amount (x*y) = p.amount x + p.amount y := by
  rw [← WithBot.coe_eq_coe, hp.coe_amount (mul_ne_zero hx hy), hp.mul,
    WithBot.coe_add, hp.coe_amount hx, hp.coe_amount hy]

theorem amount_pow (hx : x ≠ 0) (n : ℕ) : p.amount (x^n) = n * p.amount x := by
  induction n with
  | zero => simp [hp.amount_one]
  | succ n ih => rw [pow_succ, hp.amount_mul (pow_ne_zero _ hx) hx, ih]; push_cast; ring

section
variable [Fintype X] [Nonempty X]

theorem sum_tests {ι : Type} [Fintype ι] (x : ι → Test X K) :
    p (∑ i, x i) = soft (p.width τ Finset.univ + τ.side) (fun i => p (x i)) := by
  have ex (z : Test X K) : ∃ (α : Type) (_ : Finite α) (A : Format X α) (t : α → K),
      z = Test.mk A t := by
    induction z using Test.ind
    exact ⟨_,inferInstance,_,_,rfl⟩
  choose α _ A t h using fun i => ex (x i)
  have hA (i) : (A i).On Finset.univ := fun _ hn => (hn (Finset.mem_univ _)).elim
  simp only [h]
  rw [← Test.mk_direct _ Finset.univ_nonempty Finset.mem_univ A hA]
  exact hp.direct _ _ A hA t

theorem two : p 2 = ↑((p.width τ Finset.univ + τ.side) * Real.log 2) := by
  have h := hp.diag_bit _ Finset.univ_nonempty
  rw [eval, Test.mk_diag _ _ Finset.mem_univ] at h
  simpa using h

end

theorem add_le [Finite X] [Nonempty X] (x y : Test X K) :
    p (x+y) ≤ max (p x) (p y) + p 2 := by
  let := Fintype.ofFinite X
  let t : Bool → Test X K := fun i => if i then x else y
  rw [show x+y = ∑ i, t i by simp [t], hp.sum_tests, hp.two,
    show (2 : ℝ) = Nat.card Bool by simp]
  refine soft_le (hp.param_nonneg _) ?_
  rintro (_ | _)
  · exact le_max_right ..
  · exact le_max_left ..

end WeakLaw

variable [Finite X] [Nonempty X]

theorem MatrixLaw.gauge_of_add {p : Price X K} {τ : Tariff K}
    (hp : p.MatrixLaw τ) (hna : τ.side = 0) (h1 : p 1 = 0)
    {c : ℝ} (hadd : ∀ x y, p (x+y) ≤ max (p x) (p y) + ↑c) :
    p.Gauge τ (fun _ => c) where
  toMatrixLaw := hp
  unit := h1
  crude := by
    intro _ _ s hs A hA t u z
    refine (hp.of_restricts ((Test.Restricts.fold_add hna ..).mul_right z)).trans ?_
    rw [add_mul]
    exact hadd ..

/-- Logarithmic semiring character of scale w (positive w corresponds
to ordinary nonnegative values p_real, via w·log p_real). -/
structure IsCharacter (p : Price X K) (w : ℝ) : Prop where
  zero : p 0 = ⊥
  one : p 1 = 0
  mul (x y) : p (x*y) = p x + p y
  add (x y) : p (x+y) = soft w (fun i : Bool => if i then p x else p y)
  mono : ∀ ⦃x y⦄, Ordinary x y → p x ≤ p y

end Price

open Price

theorem mem_spectrum_iff [UpgradeAPI] [Finite X] [Nonempty X] {w : ℝ} (hw : 0 ≤ w)
    {p : Price X K} : p ∈ spectrum X K w ↔ p.IsCharacter w := by
  constructor
  · rintro ⟨hp,hw'⟩
    refine ⟨hp.bot.mpr rfl, hp.one, hp.mul, ?_, fun _ _ h => hp.of_restricts h⟩
    intro x y
    let := Fintype.ofFinite X
    rw [hp.two, WithBot.coe_eq_coe] at hw'
    rw [← mul_right_cancel₀ (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne' hw']
    let v : Bool → Test X K := fun i => if i then x else y
    rw [show x+y = ∑ i, v i by simp [v], hp.sum_tests]
    congr 1
    ext i
    cases i <;> rfl
  · intro hp
    have hu := MatrixLaw.of_rel hp.zero (fun _ _ h => hp.mono h)
    have hg := hu.gauge_of_add rfl hp.one (fun x y => by
      rw [hp.add]
      refine soft_le hw ?_
      rintro (_|_)
      · exact le_max_right ..
      · exact le_max_left ..)
    refine ⟨(hg.weakLaw hp.mul).law_of_nonarch rfl, ?_⟩
    rw [show (2 : Test X K) = 1+1 from one_add_one_eq_two.symm, hp.add]
    simpa only [ite_self, hp.one, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat,
      zero_add] using soft_const (ι := Bool) hw 0

end OAI.NumberTheory.Langlands.Tensor
