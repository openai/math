module

public import Mathlib.Dynamics.PeriodicPts.Defs
public import OAI.NumberTheory.Langlands.LatticeModifications.Weighted
public import Mathlib.Algebra.Field.Rat
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.EquivFin

/-! # Choosing root and position in cycles of a permutation -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Function

variable {I : Type} (s : Equiv.Perm I)

structure Roots where
  root : I → I
  pos : I → ℕ
  root_step i : root (s i) = root i
  pos_lt i : pos i < minimalPeriod s (root i)
  pow_pos i : (s ^ pos i) (root i) = i

namespace Roots

lemma pow_step (i : I) (n : ℕ) : (s ^ (n+1)) i = s ((s ^ n) i) := by
  rw [pow_succ']; rfl

lemma pow_iterate (i : I) (n : ℕ) : (s ^ n) i = s^[n] i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_step, ih, iterate_succ_apply']

lemma period (i : I) : (s ^ minimalPeriod s i) i = i :=
  (pow_iterate ..).trans (isPeriodicPt_minimalPeriod ..)

variable [Finite I]

lemma periodic (i : I) : i ∈ periodicPts s :=
  s.injective.mem_periodicPts i

lemma period_pos (i : I) : 0 < minimalPeriod s i :=
  minimalPeriod_pos_of_mem_periodicPts (periodic s i)

lemma period_step (i : I) : minimalPeriod s (s i) = minimalPeriod s i :=
  minimalPeriod_apply (periodic s i)

private lemma roots_aux (P : Option I) : ∃ r : Roots s, ∀ i, P = some i → r.root i = i := by
  classical
  let O (i : I) := {j | ∃ n, s^[n] j = i}
  have self i : i ∈ O i := ⟨0,rfl⟩
  have step i : O (s i) = O i := by
    ext j
    constructor
    · let n := minimalPeriod s i - 1
      rintro ⟨m,h⟩
      refine ⟨n+m, ?_⟩
      rw [iterate_add_apply, h, ← iterate_succ_apply,
        show n.succ = _ from Nat.sub_add_cancel (period_pos s i)]
      exact isPeriodicPt_minimalPeriod ..
    · rintro ⟨m,h⟩
      exact ⟨m+1, by rw [iterate_succ_apply', h]⟩
  have pick (o : {S : Set I // S.Nonempty}) : ∃ j ∈ o.val, ∀ i ∈ o.val, P = some i → j = i := by
    by_cases h : ∃ i ∈ o.val, P = some i
    · obtain ⟨i, hi, rfl⟩ := h
      exact ⟨i,hi,fun _ _ h => Option.some.inj h⟩
    · obtain ⟨j,hj⟩ := o.property
      exact ⟨j,hj,fun _ hi e => (h ⟨_,hi,e⟩).elim⟩
  choose pick mem hp using pick
  let o (i : I) : {S : Set I // S.Nonempty} := ⟨O i, _, self i⟩
  have pos i : ∃ n < minimalPeriod s (pick (o i)), (s ^ n) (pick (o i)) = i := by
    obtain ⟨m,hm⟩ := mem (o i)
    exact ⟨_, Nat.mod_lt m (period_pos ..), by
      rw [pow_iterate, (isPeriodicPt_minimalPeriod ..).iterate_mod_apply m, hm]⟩
  choose pos lt pow using pos
  exact ⟨⟨_, pos, fun i => congrArg pick (Subtype.ext (step i)), lt, pow⟩,
    fun i => hp (o i) i (self i)⟩

instance : Nonempty (Roots s) := (roots_aux s none).nonempty

lemma exists_root (i : I) : ∃ r : Roots s, r.root i = i :=
  let ⟨r,h⟩ := roots_aux s (some i)
  ⟨r, h i rfl⟩

omit [Finite I]
variable {s} (r : Roots s)

lemma pos_eq {i j : I} {n : ℕ} (hr : r.root i = j)
    (hlt : n < minimalPeriod s j) (hn : (s^n) j = i) : r.pos i = n := by
  cases hr
  apply iterate_injOn_Iio_minimalPeriod (Set.mem_Iio.mpr (r.pos_lt i)) hlt
  dsimp only
  rw [← pow_iterate, ← pow_iterate, r.pow_pos, hn]

lemma pos_eq_zero (i : I) : r.pos i = 0 ↔ r.root i = i := by
  constructor
  · intro h
    simpa [h] using r.pow_pos i
  · intro h
    exact r.pos_eq rfl ((Nat.zero_le _).trans_lt (r.pos_lt i)) h

lemma pow_next (i : I) : (s ^ (r.pos i + 1)) (r.root i) = s i := by
  rw [pow_step, r.pow_pos]

lemma step (i : I) :
    r.pos (s i) = r.pos i + 1 ∨
    (r.pos (s i) = 0 ∧ r.pos i + 1 = minimalPeriod s (r.root i) ∧ r.root i = s i) := by
  rcases lt_or_eq_of_le (show r.pos i + 1 ≤ _ from r.pos_lt i) with h | h
  · exact .inl (r.pos_eq (r.root_step i) h (r.pow_next i))
  · have he : r.root i = s i := by simpa [h, period] using r.pow_next i
    exact .inr ⟨(r.pos_eq_zero _).mpr ((r.root_step i).trans he), h, he⟩

lemma root_root (i : I) : r.root (r.root i) = r.root i := by
  have aux n : r.root ((s ^ n) (r.root i)) = r.root (r.root i) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_step, root_step, ih]
  simpa [r.pow_pos] using (aux (r.pos i)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Roots

end

/-! # Potential formula for slopes -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Weighted

variable {I : Type} (M : Weighted I)

lemma cost_zero (i : I) : M.cost 0 i = 0 := by simp [cost]

lemma cost_succ (n : ℕ) (i : I) :
    M.cost (n+1) i = M.cost n i + M.weight ((M.perm ^ n) i) :=
  Finset.sum_range_succ ..

variable [Finite I]

lemma period_pos (i : I) : 0 < M.period i := Roots.period_pos ..

lemma period_mul_slope (i : I) :
    M.period i * M.slope i = (M.cost (M.period i) i : ℚ) :=
  mul_div_cancel₀ _ (by exact_mod_cast (M.period_pos i).ne')

/-- Local version: a potential equation on an invariant property computes
the slope there. -/
lemma slope_on (q : I → ℚ) (P : I → Prop) (a : ℚ)
    (h : ∀ i, P i → P (M.perm i))
    (e : ∀ i, P i → (M.weight i : ℚ) = a + q i - q (M.perm i))
    {i : I} (hi : P i) : M.slope i = a := by
  have step (n : ℕ) : P ((M.perm ^ n) i) ∧
      (M.cost n i : ℚ) = n*a + q i - q ((M.perm ^ n) i) := by
    induction n with
    | zero => simpa [cost_zero]

    | succ n ih =>
      rw [Roots.pow_step]
      refine ⟨h _ ih.1, ?_⟩
      rw [cost_succ, Int.cast_add, ih.2, e _ ih.1, Nat.cast_succ]
      ring
  apply mul_left_cancel₀ (show (M.period i : ℚ) ≠ 0 by exact_mod_cast (M.period_pos i).ne')
  rw [period_mul_slope, (step _).2, Roots.period, add_sub_cancel_right]

lemma slope_eq (a q : I → ℚ) (h : ∀ i, a (M.perm i) = a i)
    (e : ∀ i, (M.weight i : ℚ) = a i + q i - q (M.perm i)) :
    M.slope = a :=
  funext fun i => M.slope_on q (fun j => a j = a i) _ (fun j hj => (h j).trans hj)
    (fun j hj => by rw [e, hj]) rfl

lemma slope_data : (∀ i, M.slope (M.perm i) = M.slope i) ∧
    ∃ q : I → ℚ, ∀ i, (M.weight i : ℚ) = M.slope i + q i - q (M.perm i) := by
  obtain ⟨r⟩ : Nonempty (Roots M.perm) := inferInstance
  let a i := M.slope (r.root i)
  let q i := (r.pos i : ℚ) * a i - M.cost (r.pos i) (r.root i)
  have ha i : a (M.perm i) = a i := congrArg M.slope (r.root_step i)
  have e i : (M.weight i : ℚ) = a i + q i - q (M.perm i) := by
    have h : q (M.perm i) =
        ((r.pos i + 1 : ℕ) : ℚ)*a i - M.cost (r.pos i+1) (r.root i) := by
      dsimp only [q]
      rw [ha, r.root_step]
      rcases r.step i with h | ⟨h,g,_⟩
      · rw [h]
      · change _ = M.period _ at g
        rw [h,g]
        simp [a, period_mul_slope, cost_zero]
    rw [h, cost_succ, r.pow_pos, Int.cast_add, Nat.cast_add, Nat.cast_one]
    dsimp only [q]; ring
  rw [M.slope_eq a q ha e]
  exact ⟨ha, q, e⟩

@[simp] lemma slope_perm (i : I) : M.slope (M.perm i) = M.slope i :=
  M.slope_data.1 i

def potential : I → ℚ := M.slope_data.2.choose

lemma weight_eq (i : I) :
    (M.weight i : ℚ) = M.slope i + M.potential i - M.potential (M.perm i) :=
  M.slope_data.2.choose_spec i

lemma Reduced.eq_one {M : Weighted I} (h : M.Reduced) (e : M.slope = 0) : M = 1 := by
  have aux i : M.perm i = i ∧ M.weight i = 0 := by
    obtain ⟨a,ha,r,hr,hw⟩ := h i
    have hc : M.cost (M.period i) i = r := calc
      _ = ∑ b ∈ Finset.range (M.period i), if b = a then r else 0 :=
        Finset.sum_congr rfl fun _ hb => hw _ (Finset.mem_range.mp hb)
      _ = _ := by simp [ha]
    have hz : r = 0 := by
      simpa [hc, e] using (M.period_mul_slope i).symm
    rw [hz] at hw hr
    have h1 : M.period i = 1 := by simpa using hr
    constructor
    · have : (M.perm ^ M.period i) i = i := Roots.period ..
      rwa [h1, pow_one] at this
    · simpa using hw 0 (M.period_pos i)
  exact Weighted.ext (Equiv.ext fun i => (aux i).1) (funext fun i => (aux i).2)

end OAI.NumberTheory.Langlands.LatticeModifications.Weighted

end
end

/-! # Sums of slopes on an invariant region -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Weighted

variable {I : Type} [Fintype I] (M : Weighted I)

lemma sum_slope_mul (a : I → ℚ) (h : ∀ i, a (M.perm i) = a i) :
    ∑ i, a i * M.slope i = ∑ i, a i * M.weight i := by
  have hc : ∑ i, a i * M.potential (M.perm i) = ∑ i, a i * M.potential i := by
    simpa [h] using Equiv.sum_comp M.perm (fun i => a i * M.potential i)
  simp only [M.weight_eq, mul_sub, mul_add, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, hc, add_sub_cancel_right]

lemma sum_pos :
    ∑ i, max (M.slope i) 0 = ∑ i, if 0 < M.slope i then (M.weight i : ℚ) else 0 := by
  let a (i : I) : ℚ := if 0 < M.slope i then 1 else 0
  have ht i : max (M.slope i) 0 = a i * M.slope i := by
    simp only [a]
    split
    · rw [one_mul, max_eq_left (le_of_lt ‹_›)]
    · rw [zero_mul, max_eq_right (not_lt.mp ‹_›)]
  simp_rw [ht]
  rw [sum_slope_mul M a (by simp [a])]
  simp [a, ite_mul]

end OAI.NumberTheory.Langlands.LatticeModifications.Weighted

end
end

/-! # Change depths to collect all weight at the root -/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Weighted

variable {I : Type} (M : Weighted I)

@[expose] def target (d : I → ℤ) (i : I) :=
  min (d i) (M.weight i + d (M.perm i))

lemma target_le (d : I → ℤ) (i : I) : M.target d i ≤ d i := min_le_left ..

variable [Fintype I]

/-- Depth choice collecting weight at one position per cycle. -/
structure Collected (d : I → ℤ) : Prop where
  roots : ∃ r : Roots M.perm.symm,
    ∀ i, r.pos i ≠ 0 → d i = M.weight i + d (M.perm i)
  length : ∑ i, ((d i : ℚ) - M.target d i) = ∑ i, max (-M.slope i) 0

private lemma length_aux (d : I → ℤ)
    (h : ∀ i, if M.slope i < 0 then M.weight i + d (M.perm i) ≤ d i
                else d i ≤ M.weight i + d (M.perm i)) :
    ∑ i, ((d i : ℚ) - M.target d i) = ∑ i, max (-M.slope i) 0 := by
  let a (i : I) : ℚ := if M.slope i < 0 then -1 else 0
  have ha i : a (M.perm i) = a i := by simp [a]
  have hc : ∑ i, a i * d (M.perm i) = ∑ i, a i * d i := by
    simpa [ha] using Equiv.sum_comp M.perm (fun i => a i * d i)
  have hd i : (d i : ℚ) - M.target d i = a i * (M.weight i + d (M.perm i) - d i : ℚ) := by
    specialize h i
    simp only [target, a]
    split at h
    · rw [ite_eq_left ‹_›, min_eq_right h, Int.cast_add]; ring
    · rw [ite_eq_right ‹_›, min_eq_left h, sub_self, zero_mul]
  have he i : max (-M.slope i) 0 = a i * M.slope i := by
    simp only [a]
    split
    · rw [neg_one_mul, max_eq_left (neg_nonneg.mpr (le_of_lt ‹_›))]
    · rw [zero_mul, max_eq_right (neg_nonpos.mpr (not_lt.mp ‹_›))]
  simp only [hd, he, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hc,
    add_sub_cancel_right, M.sum_slope_mul a ha]

lemma exists_collected : ∃ d, M.Collected d := by
  obtain ⟨r⟩ : Nonempty (Roots M.perm.symm) := inferInstance
  let q i := r.pos i * M.slope i + M.potential i - M.potential (r.root i)
  have hroot i : r.root (M.perm i) = r.root i := by
    simpa using (r.root_step (M.perm i)).symm
  have step i (h : r.pos i ≠ 0) : r.pos i = r.pos (M.perm i) + 1 := by
    have g := r.step (M.perm i)
    simpa [h] using g
  have next i (h : r.pos i ≠ 0) : q i = M.weight i + q (M.perm i) := by
    simp only [q, step i h, hroot, slope_perm, M.weight_eq, Nat.cast_add, Nat.cast_one]; ring
  have ex i : ∃ z : ℤ, (z : ℚ) = q i := by
    induction hi : r.pos i generalizing i with
    | zero => exact ⟨0, by simp [q, hi, (r.pos_eq_zero i).mp hi]⟩
    | succ n ih =>
      have hn : r.pos i ≠ 0 := by simp [hi]
      obtain ⟨z,hz⟩ := ih (M.perm i) (by have := step i hn; omega)
      exact ⟨_, (Int.cast_add (M.weight i) z).trans (by rw [hz, ← next i hn])⟩
  choose d hd using ex
  have go i (h : r.pos i ≠ 0) : d i = M.weight i + d (M.perm i) := by
    have he := next i h
    simp only [← hd] at he
    exact_mod_cast he
  refine ⟨d, ⟨⟨r,go⟩, length_aux M d fun i => ?_⟩⟩
  by_cases hi : r.pos i = 0
  · have he : M.weight i + (d (M.perm i) : ℚ) - d i =
        (r.pos (M.perm i) + 1 : ℚ) * M.slope i := by
      simp only [hd, q, hi, hroot, slope_perm, M.weight_eq, Nat.cast_zero]; ring
    have hp := add_nonneg (Nat.cast_nonneg (α := ℚ) (r.pos (M.perm i))) zero_le_one
    split
    · have := sub_nonpos.mp (le_of_eq_of_le he
        (mul_nonpos_of_nonneg_of_nonpos hp (le_of_lt ‹_›)))
      exact_mod_cast this
    · have := sub_nonneg.mp (le_trans (mul_nonneg hp (not_lt.mp ‹_›)) he.ge)
      exact_mod_cast this
  · rw [go i hi]; simp

end OAI.NumberTheory.Langlands.LatticeModifications.Weighted

end
end
