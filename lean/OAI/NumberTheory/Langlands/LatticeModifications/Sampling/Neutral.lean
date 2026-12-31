module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! # Coarse reduction for varying normed rings -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open Real Filter

variable {ι : Type} {R : ι → Type} [∀ i, NormedCommRing (R i)]
variable (l : Filter ι)

/-- Coarsely bounded. -/
def Mild (x : ∀ i, R i) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ᶠ i in l, ‖x i‖ ≤ exp r

/-- Uniformly small. -/
def Slight (x : ∀ i, R i) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l, ‖x i‖ ≤ exp (-r)

variable {l}
variable {S : ι → Type} [∀ i, NormedCommRing (S i)] {x y : ∀ i, R i}

lemma Mild.mono (h : Mild l x) {z : ∀ i, S i} (le : ∀ᶠ i in l, ‖z i‖ ≤ ‖x i‖) : Mild l z := by
  intro r hr
  filter_upwards [le,h r hr] with i using le_trans

lemma Mild.of_le (le : ∀ᶠ i in l, ‖x i‖ ≤ 1) : Mild l x :=
  fun _ hr => le.mono fun _ hi => hi.trans (one_le_exp hr.le)

lemma Slight.mono (h : Slight l x) {z : ∀ i, S i}
    (le : ∀ᶠ i in l, ‖z i‖ ≤ ‖x i‖) : Slight l z := by
  obtain ⟨r,p,h⟩ := h
  refine ⟨r,p,?_⟩
  filter_upwards [le,h] with i using le_trans

lemma Slight.lt_one (h : Slight l x) : ∀ᶠ i in l, ‖x i‖ < 1 := by
  obtain ⟨r,p,h⟩ := h
  exact h.mono fun _ hi => hi.trans_lt (exp_lt_one_iff.mpr (neg_lt_zero.mpr p))

lemma Slight.mild (h : Slight l x) : Mild l x :=
  .of_le (h.lt_one.mono fun _ => le_of_lt)

lemma Slight.of_zero (e : ∀ᶠ i in l, x i = 0) : Slight l x :=
  ⟨1,one_pos,e.mono fun i hi => by rw [hi,norm_zero]; positivity⟩

lemma Mild.neg (h : Mild l x) : Mild l (-x) :=
  h.mono (.of_forall fun _ => by simp)

lemma Slight.neg (h : Slight l x) : Slight l (-x) :=
  h.mono (.of_forall fun _ => by simp)

lemma Mild.mul (hx : Mild l x) (hy : Mild l y) : Mild l (x * y) := by
  intro r hr
  filter_upwards [hx _ (half_pos hr),hy _ (half_pos hr)] with i h k
  exact (norm_mul_le ..).trans ((mul_le_mul h k (norm_nonneg _) (exp_pos _).le).trans_eq
    (by rw [← exp_add,add_halves]))

lemma Slight.mul (hx : Slight l x) (hy : Mild l y) : Slight l (x * y) := by
  obtain ⟨r,hr,h⟩ := hx
  refine ⟨_,half_pos hr,?_⟩
  filter_upwards [h,hy _ (half_pos hr)] with i h k
  exact (norm_mul_le ..).trans ((mul_le_mul h k (norm_nonneg _) (exp_pos _).le).trans_eq
    (by rw [← exp_add]; congr 1; ring))

lemma Mild.one [∀ i, NormOneClass (R i)] : Mild l (1 : ∀ i, R i) :=
  .of_le (.of_forall fun _ => by simp)

lemma Mild.pow [∀ i, NormOneClass (R i)] (hx : Mild l x) (n : ℕ) : Mild l (x ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact .one
  | succ n ih => rw [pow_succ]; exact ih.mul hx

section
variable (pw : ∀ i (a : R i) (n : ℕ), ‖a ^ n‖ = ‖a‖ ^ n)
include pw

lemma Slight.of_pow {n : ℕ} (h : Slight l (x ^ n)) : Slight l x := by
  obtain ⟨r,hr,h⟩ := h
  rcases n with _|n
  · exact .of_zero (h.mono fun i b => False.elim ((show 1 ≤ exp (-r) by
      rwa [Pi.pow_apply,pw,pow_zero] at b).not_gt (by simpa using hr)))
  set m := n.succ
  have pos : 0 < (m : ℝ) := by positivity
  refine ⟨r/m, by positivity,?_⟩
  filter_upwards [h] with i b
  apply le_of_pow_le_pow_left₀ (show m ≠ 0 by simp [m]) (exp_pos _).le
  rwa [Pi.pow_apply,pw, ← show exp (-(r/m)) ^ m = exp (-r) by
    rw [← exp_nat_mul]; congr 1; field_simp] at b


lemma Mild.of_pow {n : ℕ} (n0 : n ≠ 0) (h : Mild l (x ^ n)) : Mild l x := by
  intro r hr
  filter_upwards [h (n*r) (by positivity)] with i b
  apply le_of_pow_le_pow_left₀ n0 (exp_pos _).le
  rwa [Pi.pow_apply,pw,exp_nat_mul] at b

end

variable [∀ i, IsUltrametricDist (R i)]

lemma Mild.add (hx : Mild l x) (hy : Mild l y) : Mild l (x+y) := by
  intro r hr
  filter_upwards [hx r hr,hy r hr] with i hi ki
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hi ki)

lemma Slight.add (hx : Slight l x) (hy : Slight l y) : Slight l (x+y) := by
  obtain ⟨_,hr,h⟩ := hx
  obtain ⟨_,hs,k⟩ := hy
  refine ⟨_,lt_min hr hs,?_⟩
  filter_upwards [h,k] with i hi ki
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le
    (hi.trans (exp_le_exp.mpr (neg_le_neg (min_le_left ..))))
    (ki.trans (exp_le_exp.mpr (neg_le_neg (min_le_right ..)))))

lemma Mild.sub (hx : Mild l x) (hy : Mild l y) : Mild l (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma Slight.sub (hx : Slight l x) (hy : Slight l y) : Slight l (x-y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg


lemma Mild.of_sub (hy : Mild l y) (h : Mild l (x-y)) : Mild l x := by
  simpa using h.add hy

variable (l R) [∀ i, NormOneClass (R i)]

def mildRing : Subring (∀ i, R i) where
  carrier := { x | Mild l x }
  zero_mem' := Mild.of_le (.of_forall fun _ => by simp)
  one_mem' := Mild.one
  add_mem' := Mild.add
  mul_mem' := Mild.mul
  neg_mem' := Mild.neg

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
