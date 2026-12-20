module

public import OAI.NumberTheory.ShaFiniteness.Flags.Reg
public import OAI.NumberTheory.ShaFiniteness.Flags.Action

/-!
# The meter apartment and its Euclidean geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR MeasureTheory ProbabilityTheory
open scoped ENNReal

variable {S T : Finset ℕ}

lemma varianceBits_nonneg (a : Vec) : 0 ≤ varianceBits a :=
  mul_nonneg (Real.log_nonneg (by norm_num)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

@[simp] lemma varianceBits_zero : varianceBits 0 = 0 := by simp [varianceBits]

lemma varianceBits_eq {a : Vec} (h : a.support ⊆ S) :
    varianceBits a = Real.log 2 * ∑ i ∈ S, (a i) ^ 2 :=
  congrArg _ (Finset.sum_subset h fun i _ hi => by simp [Finsupp.notMem_support_iff.mp hi])

lemma varianceBits_smul (s : ℝ) (a : Vec) :
    varianceBits (s • a) = s ^ 2 * varianceBits a := by
  rw [varianceBits_eq Finsupp.support_smul, varianceBits]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_left_comm ..

lemma varianceBits_rename (a : Vec) (e : ℕ ↪ ℕ) :
    varianceBits (a.embDomain e) = varianceBits a := by
  simp [varianceBits]

lemma ones_apply (S : Finset ℕ) (i : ℕ) :
    ones S i = if i ∈ S then 1 else 0 := by
  simp [ones, Finsupp.single_apply]

@[simp] lemma support_ones (S : Finset ℕ) : (ones S).support = S := by
  ext; simp [ones_apply]

@[simp] lemma ones_empty : ones ∅ = 0 := by simp [ones]

@[simp] lemma ones_singleton (i : ℕ) : ones {i} = Finsupp.single i 1 := by simp [ones]

lemma ones_union (h : Disjoint S T) : ones (S ∪ T) = ones S + ones T :=
  Finset.sum_union h

lemma embDomain_ones (S : Finset ℕ) (e : ℕ ↪ ℕ) :
    (ones S).embDomain e = ones (S.map e) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    unfold ones at ih ⊢
    rw [Finset.map_insert, Finset.sum_insert hi, Finsupp.embDomain_add, ih,
      Finsupp.embDomain_single, Finset.sum_insert (by simpa)]

lemma varianceBits_ones (S : Finset ℕ) :
    varianceBits (ones S) = S.card * Real.log 2 := by
  simp [varianceBits, ones_apply, mul_comm]

lemma Reg.variance {α : Type*} (q : Reg α) :
    varianceBits (ones q.bits) = Real.log (Nat.card α) := by
  rw [varianceBits_ones,
    q.card_eq,
    Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]

namespace Meter

variable {X : Type*} [Flags X] (m : Meter X)
variable {a b : Vec}

@[simp] lemma len_dial (a : Vec) : len (m.dial a) = 0 := by
  rw [← sub_zero (len _), ← len_zero (X := X), ← displ_mean, m.dial_law,
    integral_smul_measure, integral_id_gaussianReal, smul_zero, len_zero]

lemma size_dial_sq (a : Vec) :
    size (m.dial a) ^ 2 = rate X * varianceBits a := by
  simpa only [sub_zero, m.dial_zero, size] using m.dial_dist_sq a 0

lemma pair_dial (ha : a.support ⊆ S) (hb : b.support ⊆ S) :
    pair (m.dial a) (m.dial b) =
      rate X * Real.log 2 * ∑ i ∈ S, a i * b i := by
  rw [pair, m.size_dial_sq, m.size_dial_sq, m.dial_dist_sq,
    varianceBits_eq ha, varianceBits_eq hb,
    varianceBits_eq (Finsupp.support_sub.trans (Finset.union_subset ha hb))]
  simp only [Finsupp.sub_apply, sub_sq, mul_assoc, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum]
  ring

lemma pair_dial_add (a b c : Vec) :
    pair (m.dial (a + b)) (m.dial c) =
      pair (m.dial a) (m.dial c) + pair (m.dial b) (m.dial c) := by
  let S := a.support ∪ b.support ∪ c.support
  have hc : c.support ⊆ S := Finset.subset_union_right
  rw [m.pair_dial (Finsupp.support_add.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_left.trans Finset.subset_union_left) hc,
    m.pair_dial (Finset.subset_union_right.trans Finset.subset_union_left) hc]
  simp [add_mul, Finset.sum_add_distrib, mul_add]

lemma pair_dial_smul (s : ℝ) (a b : Vec) :
    pair (m.dial (s • a)) (m.dial b) = s * pair (m.dial a) (m.dial b) := by
  rw [m.pair_dial (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  simp only [Finsupp.smul_apply, smul_eq_mul, mul_assoc s, ← Finset.mul_sum]
  ring

lemma dial_add (a b : Vec) : m.dial (a + b) = cadd (m.dial a) (m.dial b) := by
  have left : pair (m.dial a) (m.dial (a + b)) =
      size (m.dial a) ^ 2 + pair (m.dial a) (m.dial b) := by
    rw [pair_comm, m.pair_dial_add, pair_self, pair_comm]
  have right : pair (m.dial b) (m.dial (a + b)) =
      pair (m.dial a) (m.dial b) + size (m.dial b) ^ 2 := by
    rw [pair_comm, m.pair_dial_add, pair_self]
  apply eq_cadd
  rw [← pair_self (m.dial (a+b)), m.pair_dial_add, left, right]
  exact le_of_eq (by ring)

lemma dial_smul {s : ℝ} (hs : 0 ≤ s) (a : Vec) : m.dial (s • a) = dil s (m.dial a) := by
  apply dist_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [dist_sq_eq, pair_dil_right hs, m.pair_dial_smul, pair_self, size_dil hs,
    mul_pow, m.size_dial_sq, m.size_dial_sq, varianceBits_smul]
  ring

lemma pair_dial_of_disjoint (h : Disjoint a.support b.support) :
    pair (m.dial a) (m.dial b) = 0 := by
  rw [m.pair_dial Finset.subset_union_left Finset.subset_union_right]
  rw [Finset.sum_eq_zero, mul_zero]
  intro i _
  by_cases hi : i ∈ a.support
  · exact mul_eq_zero_of_right _ (Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hi))
  · exact mul_eq_zero_of_left (Finsupp.notMem_support_iff.mp hi) _

lemma flat_dial : ConeFlat (Set.range m.dial) where
  zero_mem := ⟨0, m.dial_zero⟩
  dil_mem := by
    rintro _ ⟨a,rfl⟩ t
    rcases le_total t 0 with h | h
    · rw [dil_nonpos h]; exact ⟨0, m.dial_zero⟩
    · exact ⟨_, m.dial_smul h a⟩
  cadd_mem := by
    rintro _ _ ⟨a,rfl⟩ ⟨b,rfl⟩; exact ⟨_, m.dial_add a b⟩
  linear := by
    rintro _ _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ ⟨c,rfl⟩; rw [← m.dial_add, m.pair_dial_add]

@[simp] lemma len_eval (z : Chamber) : len (m.eval z) = 0 := by simp [eval]

lemma size_eval_sq (z : Chamber) : size (m.eval z) ^ 2 = rate X * varianceBits z.vec := by
  rw [eval, size_gateAct, m.size_dial_sq]

lemma law_eval (z : Chamber) : displ 0 (m.eval z) =
    ENNReal.ofReal (rate X) • gaussianReal 0 (varianceBits z.vec).toNNReal := by
  rw [eval, marginal_gateAct, m.dial_law]

@[simp] lemma eval_one (a : Vec) : m.eval ⟨1,a⟩ = m.dial a :=
  gateAct_one ..

@[simp] lemma eval_zero (g : Gate) : m.eval ⟨g,0⟩ = 0 := by
  change m.act g (m.dial 0) = _
  rw [m.dial_zero, act, gateAct_zero]

lemma act_eval (g : Gate) (z : Chamber) :
    m.act g (m.eval z) = m.eval ⟨g * z.gate, z.vec⟩ :=
  (gateAct_mul ..).symm

lemma dil_eval {s : ℝ} (hs : 0 ≤ s) (z : Chamber) :
    dil s (m.eval z) = m.eval ⟨z.gate, s • z.vec⟩ := by
  simp only [eval, m.dial_smul hs, act, gateAct_dil]

end Meter
end OAI.NumberTheory.ShaFiniteness
