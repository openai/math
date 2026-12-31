module

public import OAI.NumberTheory.Langlands.LatticeModifications.Windlass.Recipe

/-!
# Charges are one-sided

Every intermediate-layer rate is nonnegative. The total is a
second moment in the weight table, the same for every leg.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Windlass

variable {n : ℕ} {E I : Type}

/-- The multiset of weights along a wire should be symmetric in
rows and the same on every wire. -/
def Balanced (w : Weights n E I) : Prop :=
  ∀ (e f : E) (σ : Equiv.Perm (Fin n)), ∃ τ : Equiv.Perm I,
    ∀ i j, w (τ i) f j = w i e (σ j)

namespace Stroke

variable (s : Stroke n E) {w : Weights n E I} (hw : Balanced w)

include hw in
lemma paired :
    ∃ τ : Equiv.Perm I, ∀ i, s.torque w (τ i) = -s.torque w i ∧
      s.torque w i = s.span w i - s.span w (τ i) := by
  obtain ⟨τ, h⟩ := hw s.wire s.wire (Equiv.swap s.shaft s.second)
  exact ⟨τ, fun i => by simp [torque_eq, span, h]⟩

variable [Fintype I]

include hw in
lemma zero_torque : ∑ i, s.torque w i = 0 := by
  obtain ⟨τ, h⟩ := s.paired hw
  have hh := Equiv.sum_comp τ (s.torque w)
  simp_rw [(h _).1, Finset.sum_neg_distrib] at hh
  omega

def moment (w : Weights n E I) : ℤ := ∑ i, s.torque w i * s.span w i

lemma moment_eq :
    s.moment w = ∑ i, (w i s.wire s.shaft - w i s.wire s.second) *
      w i s.wire s.shaft := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [torque_eq, span, ← mul_sub,
    mul_mul_mul_comm, show s.spin * s.spin = 1 by unfold spin; split <;> decide, one_mul]

include hw in
lemma moment_common (t : Stroke n E) : s.moment w = t.moment w := by
  obtain ⟨τ, h⟩ := hw s.wire t.wire (.refl _)
  rw [t.moment_eq, ← Equiv.sum_comp τ, s.moment_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h,h]
  rfl

end Stroke

namespace Recipe

variable [DecidableEq I] [Fintype I] {w : Weights n E I} {s : Stroke n E}
  (a : Recipe w s)

/-- Charge at each jump, in negative-panel units. -/
def rate (j : a.Jump) : ℤ := ((a.expansion j).bill s w).rate

lemma read_rate : a.rate none = s.torque w a.read := by
  simp [rate, Expansion.bill, Stroke.bill, moves_read]

lemma nonneg_some (hw : Balanced w) (j : Fin a.b) :
    0 ≤ a.rate (some j) := by
  obtain ⟨τ, h⟩ := s.paired hw
  let f (i : I) := if (a.expansion (some j)).Moves i then s.torque w i else 0
  change 0 ≤ ∑ i, f i
  suffices 0 ≤ ∑ i, (f i + f (τ i)) by
    rw [Finset.sum_add_distrib, Equiv.sum_comp] at this; omega
  refine Finset.sum_nonneg fun i _ => ?_
  have hr (i : I) : 0 ≤ mark a.read i ∧ mark a.read i ≤ 1 := by
    unfold mark
    split <;> decide
  have := hr i
  have := hr (τ i)
  simp only [f, moves_some, (h i).1, (h i).2]
  split_ifs <;> omega

omit [Fintype I] in
lemma total_move (i : I) :
    ∑ j, ((a.expansion j).late i - (a.expansion j).early i) =
      s.span w i + a.c := by
  rw [Fintype.sum_option]
  simp only [expansion, Pi.zero_apply, sub_zero]
  rw [Fin.sum_univ_eq_sum_range (fun j => a.stage j i - a.stage (j+1) i),
    Finset.sum_range_sub' (fun j => a.stage j i), a.stage_start, a.stage_end]
  omega

lemma rate_eq (j : a.Jump) :
    a.rate j =
      ∑ i, s.torque w i * ((a.expansion j).late i - (a.expansion j).early i) := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Expansion.step, add_sub_cancel_left]
  split <;> simp

lemma total_rate (hw : Balanced w) : ∑ j, a.rate j = s.moment w := by
  simp_rw [a.rate_eq]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, a.total_move, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, s.zero_torque hw, zero_mul, add_zero]
  rfl

lemma rate_nonneg (hw : Balanced w) (hr : 0 ≤ s.torque w a.read) :
    ∀ j, 0 ≤ a.rate j
  | none => a.read_rate.symm ▸ hr
  | some _ => a.nonneg_some hw _

lemma moment_pos (hw : Balanced w) (hr : 0 < s.torque w a.read) : 0 < s.moment w := by
  rw [← a.total_rate hw]
  refine Finset.sum_pos' (fun j _ => a.rate_nonneg hw hr.le j)
    ⟨none, Finset.mem_univ _, ?_⟩
  rwa [a.read_rate]

end Recipe

namespace Expansion

/-- Adding a scalar offset preserves bills. -/
def shift (f : Expansion I) (z : ℤ) : Expansion I where
  early i := f.early i + z
  late i := f.late i + z
  length i := by have := f.length i; omega

/-- The extra whole-lattice expansions have zero rate. -/
def scalar (m : I → ℤ) : Expansion I where
  early := m
  late i := m i + 1
  length i := by omega

variable [Fintype I] (s : Stroke n E) (w : Weights n E I)

lemma bill_shift (f : Expansion I) (z : ℤ) :
    (f.shift z).bill s w = f.bill s w := by
  have h : (f.shift z).Moves = f.Moves := by
    funext i; simp [Moves, shift]
  unfold bill
  congr 1

lemma scalar_rate (hw : Balanced w) (m : I → ℤ) :
    ((scalar m).bill s w).rate = 0 := by
  simpa [bill, Stroke.bill, Moves, scalar] using s.zero_torque hw

end Expansion

end OAI.NumberTheory.Langlands.LatticeModifications.Windlass
