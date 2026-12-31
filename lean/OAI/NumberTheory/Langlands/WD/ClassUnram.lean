module

public import OAI.NumberTheory.Langlands.WD.Class
public import OAI.NumberTheory.Langlands.WDTate

/-!
# Unramified twists of isomorphism classes
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W]

variable (X : WD k W)

@[simp] theorem cl_unram (a : kˣ) : (X.unram a).cl = X.cl.unram a :=
  (X.out_cl.symm.unram a).cl

@[simp] theorem cl_tate (a : ℤ) : (X.tate a).cl = X.cl.tate a := X.cl_unram _

namespace Class

variable (x y : Class k W) (a b : kˣ)

theorem tate_eq_unram (i : ℤ) : x.tate i = x.unram (qUnit W k ^ i) := rfl

theorem unram_eq :
    x.unram a = x * (line (unramChar W a) (isOpen_ker_unramChar W a)).cl := by
  cases x
  rw [← cl_unram]
  exact cl_twistChar ..

theorem r_unram : (x.unram a).r = x.r * (FRep.line (unramChar W a)).cl := by
  rw [unram_eq, r_mul, r_cl, WD.r_line]

@[simp] theorem unram_one : x.unram 1 = x := by
  cases x; rw [← cl_unram, WD.unram_one]

@[simp] theorem unram_unram : (x.unram a).unram b = x.unram (a * b) := by
  cases x; simp only [← cl_unram, WD.unram_unram]

theorem dual_unram : (x.unram a).dual = x.dual.unram a⁻¹ := by
  cases x; simp only [← cl_unram, ← cl_dual, WD.dual_unram]

theorem unram_mul_unram : x.unram a * y.unram b = (x * y).unram (a * b) := by
  cases x; cases y; simp only [← cl_unram, ← cl_tensor, WD.tensor_unram_unram]

@[simp] theorem unram_zero : (0 : Class k W).unram a = 0 := by rw [unram_eq, zero_mul]

@[simp] theorem unram_add : (x + y).unram a = x.unram a + y.unram a := by
  simp only [unram_eq, add_mul]

@[simp] theorem unram_sum {ι : Type*} (s : Finset ι) (v : ι → Class k W) :
    (∑ i ∈ s, v i).unram a = ∑ i ∈ s, (v i).unram a := by
  simp only [unram_eq, Finset.sum_mul]

variable (i j : ℤ)

@[simp] theorem tate_zero : x.tate 0 = x := by simp [tate_eq_unram]

@[simp] theorem tate_tate : (x.tate i).tate j = x.tate (i + j) := by
  simp only [tate_eq_unram, unram_unram, zpow_add]

theorem dual_tate : (x.tate i).dual = x.dual.tate (-i) := by
  simp only [tate_eq_unram, dual_unram, zpow_neg]

theorem tate_mul_tate : x.tate i * y.tate j = (x * y).tate (i + j) := by
  simp only [tate_eq_unram, unram_mul_unram, zpow_add]

end Class

end OAI.NumberTheory.Langlands.WD
