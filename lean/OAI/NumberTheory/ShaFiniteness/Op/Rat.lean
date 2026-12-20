module
public import OAI.NumberTheory.ShaFiniteness.Op.Cost

/-! # Rational operators -/

@[expose] public section
noncomputable section
set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.ShaFiniteness.Op
open OAI.NumberTheory.RankCircuits NSA Growth

variable {S : NSA.Obj.{0}} {K G : Type} [Field K] [Group G] [HIdx S]
variable {A B : Op S K G}

variable [NumberField K] {n : ℕˢ}

theorem Good.rat (h : A.Good n) : A.Rat n :=
  ⟨1, one_ne_zero, by simp, by simpa⟩

theorem Rat.supp (h : A.Rat n) : A.FiniteSupport := by
  obtain ⟨x, hx, _, k⟩ := h
  simpa [←mul_assoc, ←scalar_mul, hx] using (pure_scalar x⁻¹).supp.mul k.supp

@[simp] theorem rat_zero : (0 : Op S K G).Rat n := (good_zero).rat
@[simp] theorem rat_one : (1 : Op S K G).Rat n := (good_one).rat
@[simp] theorem rat_mask (f : IPred S) : (mask f : Op S K G).Rat n := (good_mask f).rat
@[simp] theorem rat_gate (g : G) : (gate g : Op S K G).Rat n := (good_gate g).rat

theorem Rat.neg (h : A.Rat n) : (-A).Rat n := by
  obtain ⟨x, hx, g, k⟩ := h
  exact ⟨x, hx, g, by rw [mul_neg]; exact k.neg⟩

theorem Rat.piece (h : A.Rat n) (g : G) : (A.piece g).Rat n := by
  obtain ⟨x, hx, hg, k⟩ := h
  exact ⟨x, hx, hg, by rw [←piece_scalar_mul]; exact k.piece g⟩

variable [Fits S n]

theorem Rat.add (h : A.Rat n) (k : B.Rat n) : (A+B).Rat n := by
  obtain ⟨x, hx, gx, a⟩ := h
  obtain ⟨y, hy, gy, b⟩ := k
  refine ⟨x*y, mul_ne_zero hx hy, by rw [scalar_mul]; exact gx.mul gy, ?_⟩
  rw [mul_add, scalar_mul, mul_assoc, mul_assoc, (scalar_commute x _).left_comm A]
  exact (gy.mul a).add (gx.mul b)

theorem Rat.sub (h : A.Rat n) (k : B.Rat n) : (A-B).Rat n := by
  rw [sub_eq_add_neg]; exact h.add k.neg

theorem Rat.mul (h : A.Rat n) (k : B.Rat n) : (A*B).Rat n := by
  obtain ⟨x, hx, gx, a⟩ := h
  obtain ⟨y, hy, gy, b⟩ := k
  refine ⟨x*y, mul_ne_zero hx hy, by rw [scalar_mul]; exact gx.mul gy, ?_⟩
  rw [scalar_mul, mul_assoc, (scalar_commute y A).left_comm B, ←mul_assoc]
  exact a.mul b

theorem Rat.inv {x : Hy K} (h : (scalar x : Op S K G).Rat n) :
    (scalar x⁻¹ : Op S K G).Rat n := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨y, hy, gy, a⟩ := h
  exact ⟨y*x, mul_ne_zero hy hx, by rw [scalar_mul]; exact a,
    by rw [←scalar_mul, mul_assoc, mul_inv_cancel₀ hx, mul_one]; exact gy⟩

variable {ι : Type*} {s : Finset ι} {f : ι → Op S K G}

theorem rat_sum (h : ∀ i ∈ s, (f i).Rat n) : (∑ i ∈ s, f i).Rat n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h
    rw [Finset.sum_insert hi]; exact h.1.add (ih h.2)

theorem rat_common (h : ∀ i ∈ s, (f i).Rat n) :
    ∃ x : Hy K, x ≠ 0 ∧ (scalar x : Op S K G).Good n ∧ ∀ i ∈ s, (scalar x * f i).Good n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, one_ne_zero, by simp, by simp⟩
  | insert i s hi ih =>
    simp only [Finset.forall_mem_insert] at h ⊢
    obtain ⟨x, hx, gx, a⟩ := ih h.2
    obtain ⟨y, hy, gy, b⟩ := h.1
    refine ⟨x*y, mul_ne_zero hx hy, by rw [scalar_mul]; exact gx.mul gy, ?_, ?_⟩
    · rw [scalar_mul, mul_assoc]; exact gx.mul b
    · intro j hj
      rw [mul_comm x, scalar_mul, mul_assoc]; exact gy.mul (a j hj)

end OAI.NumberTheory.ShaFiniteness.Op
