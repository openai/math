module

public import OAI.NumberTheory.Langlands.Tensor.HeightProof.Value
public import OAI.NumberTheory.Langlands.Tensor.CalculusChange

/-! Price of individual tests as placement functions. -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.HeightProof

open _root_.NumberField
open scoped Classical

variable {X K Y : Type} [Field K]
  {p : Price Y K} {t : Test X K}

theorem value_zero (law : p.Law .trivial) : value p 0 = 0 := by
  simp [value,law.bot]

theorem value_scale (law : p.Law .trivial) {r} (hr : 0 < r) (u) :
    value (p.scale r) u = r * value p u := by
  by_cases h : u = 0
  · subst u; rw [value_zero law,value_zero (law.scale_trivial hr),mul_zero]
  rw [← WithBot.coe_eq_coe, WithBot.coe_mul,
    ← price_eq law h, ← price_eq (law.scale_trivial hr) h]
  rfl

/-- Movement bound depending just on sites in s. -/
@[expose]
def Foot (t : Test X K) (s : Finset X) (C : ℝ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃p : Price Y K⦄, p.Law .trivial →
  ∀ (f g : X → Y) {d : ℝ}, 0 ≤ d →
    (∀ x ∈ s, p.gap .trivial (f x) (g x) ≤ d) →
    value (p.along g) t ≤ value (p.along f) t + C*d

variable {s : Finset X} {C : ℝ}

theorem Foot.congr (foot : Foot t s C) (law : p.Law .trivial)
    {f g : X → Y} (eq : ∀ x ∈ s, f x = g x) :
    value (p.along f) t = value (p.along g) t := by
  apply le_antisymm
  · simpa using foot law g f le_rfl (fun x hx => by rw [eq x hx,law.gap_self])
  · simpa using foot law f g le_rfl (fun x hx => by rw [eq x hx,law.gap_self])

theorem Foot.mono (foot : Foot t s C) {s' C'}
    (hs : s ⊆ s') (hc : C ≤ C') : Foot t s' C' := by
  intro _ _ law f g d hd gap
  exact (foot law f g hd (fun x hx => gap x (hs hx))).trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right hc hd))

theorem exists_foot_mk {α} [Finite α] {A : Format X α} (ha : A.On s) (u : α → K) :
    ∃ C, 0 ≤ C ∧ Foot (Test.mk A u) s C := by
  let L (x) := Real.log (Nat.card (A.Key x))
  have nn (x) : 0 ≤ L x := by
    unfold L
    cases Nat.card (A.Key x)
    · simp
    · exact Real.log_nonneg (by exact_mod_cast Nat.succ_pos _)
  let C := ∑ x ∈ s, L x
  have hc : 0 ≤ C := Finset.sum_nonneg (fun _ _ => nn _)
  refine ⟨C,hc,?_⟩
  intro _ p law f g d hd gap
  by_cases h : Test.mk A u = 0
  · simp [h,value_zero (law.along _),mul_nonneg hc hd]
  rw [← WithBot.coe_le_coe, WithBot.coe_add,
    ← price_eq (law.along g) h, ← price_eq (law.along f) h]
  change (p.along g).eval A u ≤ (p.along f).eval A u + _
  rw [Price.along_eval, Price.along_eval]
  refine (law.map_move f g ha u).trans (add_le_add le_rfl (WithBot.coe_le_coe.mpr ?_))
  unfold C
  rw [mul_comm, Finset.mul_sum]
  exact Finset.sum_le_sum (fun x hx => mul_le_mul_of_nonneg_right (gap x hx) (nn x))

theorem congr_supported {α} [Finite α] {A : Format X α} (ha : A.On s)
    (law : p.Law .trivial) {f g : X → Y}
    (eq : ∀ x ∈ s, f x = g x) (u : α → K) :
    value (p.along f) (Test.mk A u) = value (p.along g) (Test.mk A u) :=
  (exists_foot_mk ha u).choose_spec.2.congr law eq

theorem exists_foot (t : Test X K) : ∃ s C, 0 ≤ C ∧ Foot t s C := by
  induction t using Test.ind with
  | _ A u => exact ⟨_,exists_foot_mk A.on_support u⟩

theorem uniform_foot (tests : Finset (Test X K)) :
    ∃ s C, 0 ≤ C ∧ ∀ t ∈ tests, Foot t s C := by
  induction tests using Finset.induction_on with
  | empty => exact ⟨∅,0,by simp⟩
  | @insert t tests _ ih =>
    obtain ⟨s,C,h,k⟩ := ih
    obtain ⟨r,B,_,f⟩ := exists_foot t
    refine ⟨s ∪ r,max C B,h.trans (le_max_left ..),?_⟩
    intro u hu
    rcases Finset.mem_insert.mp hu with rfl|hu
    · exact f.mono Finset.subset_union_right (le_max_right ..)
    · exact (k u hu).mono Finset.subset_union_left (le_max_left ..)

theorem value_const [Nonempty X] (law : p.Law .trivial) (y) (t : Test X K) :
    value (p.along (fun _ => y)) t = 0 := by
  have k := law.along (fun _ : X => y)
  by_cases h : t = 0
  · subst t; exact value_zero k
  apply le_antisymm _ (value_nonneg k t)
  rw [← WithBot.coe_le_coe, ← price_eq k h]
  induction t using Test.ind with
  | _ A u =>
    have ne : u ≠ 0 := by simpa using h
    change (p.along (fun _ => y)).eval A u ≤ _
    simpa [Price.along_gap, law.gap_self,Tariff.vec_trivial ne] using
      k.eval_le_vec A Classical.ofNonempty u

end OAI.NumberTheory.Langlands.Tensor.HeightProof
