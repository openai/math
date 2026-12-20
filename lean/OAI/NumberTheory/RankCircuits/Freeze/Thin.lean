module

public import OAI.NumberTheory.RankCircuits.Freeze.Bill
public import OAI.NumberTheory.RankCircuits.Grid.Adelic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Igneous.Freeze
open NSA Growth ScaleSeq
open EC Square


variable {E : Env}

namespace Surf
scoped instance : AddCommMonoid (Wave E) where
  add_assoc := by standardize; exact add_assoc
  add_comm := by standardize; exact add_comm
  add_zero := by standardize; exact add_zero
  zero_add := by standardize; exact zero_add
  nsmul := nsmulRec

scoped instance : CommMonoid (Wave E) where
  mul_assoc := by standardize; exact mul_assoc
  mul_comm := by standardize; exact mul_comm
  one_mul := by standardize; exact one_mul
  mul_one := by standardize; exact mul_one
  npow k a := ★(a ^ k)
  npow_zero := by standardize; exact pow_zero
  npow_succ k := by standardize; exact (pow_succ · k)
end Surf

open scoped Surf

@[internal] def foam (a : (field E).K) : Wave E := iconst _ a

theorem foam_zero : foam 0 = (0 : Wave E) := by standardize; rfl
theorem foam_one : foam 1 = (1 : Wave E) := by standardize; rfl

@[trop_unfold] abbrev breeze := Q 27000000
@[trop_unfold] abbrev allot := pencilWidth * breeze

@[trop_unfold] def Light (a : (field E).K) : Prop := NF.weil a ≼ allot

inductive Thin : Wave E → Prop where
| watch {w r} : Watch r w → r ≼ breeze → Thin w
| salt {a} : Light a → Thin (foam a)
| add {w v} : Thin w → Thin v → Thin (w + v)
| mul {w v} : Thin w → Thin v → Thin (w * v)

variable {w v : Wave E} {a b : (field E).K}

theorem Light.zero : Light (E := E) 0 := by unfold Light; rw [NF.weil_zero]; trop
theorem Light.one : Light (E := E) 1 := by unfold Light; rw [NF.weil_one]; trop

theorem Light.mul (h : Light a) (g : Light b) : Light (a*b) := by trop [NF.weil_mul_le a b]
theorem Light.add (h : Light a) (g : Light b) : Light (a+b) := by trop [NF.weil_add_le a b]
theorem Light.div (h : Light a) (g : Light b) : Light (a/b) := by trop [NF.weil_div_le a b]

theorem Thin.zero : Thin (0 : Wave E) := foam_zero ▸ salt Light.zero
theorem Thin.one : Thin (1 : Wave E) := foam_one ▸ salt Light.one

theorem Thin.pow (h : Thin w) (n : ℕ) : Thin (w ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem Thin.sum {ι : Type*} {f : ι → Wave E} (h : ∀ i, Thin (f i)) (s : Finset ι) :
    Thin (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact zero
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

open Divisor in
theorem ward_height {n t} (h : Ward E n t a) (pos : 0 ≤ t) :
    NF.weil a ≤ t + (n:ℝˢ) * std (1 + 2 * (E.C:ℝ)^2) := by
  standardize with h pos
  refine (h.cost.ht_le ?_).trans ?_
  · exact add_nonneg ((map_zero arch).symm.le.trans (arch_mono pos))
      (nsmul_nonneg (Job.reserve_nonneg _) _)
  · rw [Job.floatCost,deg_add,deg_arch]
    refine add_le_add le_rfl ?_
    change degree _ ≤ _
    rw [map_nsmul,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (Job.reserve_deg _) (by positivity)

theorem Thin.light (h : Thin w) (p : Sensor E) : Light (w p) := by
  induction h with
  | @watch w r hw hm => trop [ward_height (hw.2 p) (by trop [hw.nonneg])]
  | salt h => rw [foam,iconst_apply]; exact h
  | add _ _ ih jh => rw [NF.row_add]; exact ih.add jh
  | mul _ _ ih jh => rw [NF.row_mul]; exact ih.mul jh

structure Buoy (w : Wave E) : Prop where
  thin : Thin w
  lit : Lit w

namespace Buoy

theorem one : Buoy (1 : Wave E) :=
  ⟨.one, by standardize; exact fun _ => one_ne_zero⟩

theorem mul (h : Buoy w) (g : Buoy v) : Buoy (w*v) := by
  refine ⟨h.thin.mul g.thin, ?_⟩
  have e := h.lit; have f := g.lit
  standardize with e f
  exact fun p => mul_ne_zero (e p) (f p)

theorem pow (h : Buoy w) (n : ℕ) : Buoy (w ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact one
  | succ n ih => rw [pow_succ]; exact ih.mul h

theorem prod {ι : Type*} {f : ι → Wave E} (h : ∀ i, Buoy (f i)) (s : Finset ι) :
    Buoy (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty]; exact one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

theorem watch {r} (h : Watch r w) (hm : r ≼ breeze) : Buoy w := ⟨.watch h hm,h.lit⟩

theorem salt (h : Light a) (ha : a ≠ 0) : Buoy (foam a) :=
  ⟨.salt h, by intro; rw [foam,iconst_apply]; exact ha⟩

end Buoy

end OAI.NumberTheory.RankCircuits.Igneous.Freeze
