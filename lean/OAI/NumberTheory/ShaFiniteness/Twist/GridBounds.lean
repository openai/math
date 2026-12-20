module

public import OAI.NumberTheory.ShaFiniteness.Twist.Inertia
public import OAI.NumberTheory.RankCircuits.Place.Wild
public import OAI.NumberTheory.RankCircuits.EC.Fix

/-!
# Ramification bounds on division fields
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Module Real

variable (E : Geo)

-- Compare Base.Tune.point_step. No care needed here in minimizing
-- the exponent: we only need that the growth divides a power of m.
private lemma gridField_step (m n : ℕ) [NeZero m] [NeZero n] (hmn : m ∣ n) :
    ∃ t : ℕ, finrank ℚ (gridField E (n*m)) ∣ finrank ℚ (gridField E n) * m ^ t := by
  let H := fixer (gridField E n)
  have fix (g : H) {P} (hp : P ∈ grid n) : E.auto g P = P :=
    fixes_gridField.mp g.property P hp
  let d (g : H) (P : Grid (n*m)) : Grid m :=
    ⟨E.auto g P - P, mem_grid.mpr (by
      have h : m • (P:Pt) ∈ grid n := mem_grid.mpr (by rw [← mul_smul]; exact P.property)
      rw [smul_sub, ← map_nsmul, fix g h, sub_self])⟩
  obtain ⟨K,hK,D,F⟩ := Aut.kill (Multiplicative.ofAdd ∘ d) (by
    intro g h
    change d (g*h) = d g + d h
    funext P
    apply Subtype.ext
    have e : E.auto g (E.auto h P - P) = E.auto h P - P := fix g (grid_mono hmn (d h P).property)
    rw [map_sub] at e
    change E.auto (g.val*h.val) P - P = E.auto g P - P + (E.auto h P - P)
    rw [E.auto_mul, ← e]
    abel)
  change _ ∣ _ * Nat.card (Grid (n*m) → Grid m) at D
  rw [Nat.card_fun,Nat.card_eq_fintype_card (α:=Grid m),Grid.card,← pow_mul] at D
  have sub : K ≤ fixer (gridField E (n*m)) := by
    intro g hg
    apply fixes_gridField.mpr
    intro P hp
    apply sub_eq_zero.mp
    exact congrArg (fun y => (Multiplicative.toAdd y ⟨P,hp⟩).val) (F g hg)
  rw [← index_fixer, ← index_fixer]
  exact ⟨_, (Subgroup.index_dvd_of_le sub).trans D⟩

lemma finrank_gridField_pow_dvd (m : ℕ) [NeZero m] (k : ℕ) :
    ∃ t : ℕ, finrank ℚ (gridField E (m^k)) ∣ finrank ℚ (gridField E m) * m ^ t := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [pow_zero, mul_one, ← index_fixer, ← index_fixer]
    exact Subgroup.index_dvd_of_le (fixer_le.mpr (gridField_mono (one_dvd _)))
  | succ k ih =>
    by_cases hk : k = 0
    · exact ⟨0, by rw [hk, Nat.zero_add, pow_one, pow_zero, mul_one]⟩
    obtain ⟨t,h⟩ := ih
    obtain ⟨u,d⟩ := gridField_step E m (m^k) (dvd_pow_self _ hk)
    refine ⟨t+u, ?_⟩
    rw [pow_succ, pow_add, ← mul_assoc]
    exact d.trans (mul_dvd_mul_right h _)

lemma cp_norm_nat_dvd {m n : ℕ} (h : m ∣ n) (p : Nat.Primes) :
    ‖(n : Cp p)‖ ≤ ‖(m : Cp p)‖ := by
  obtain ⟨k,rfl⟩ := h
  rw [Nat.cast_mul, norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (natCast_mem (cpInt p) k)

lemma neg_log_cp_norm_nat {m : ℕ} (hm : m ≠ 0) (p : Nat.Primes) :
    -log ‖(m : Cp p)‖ ≤ log m := by
  simpa using PadTrace.nat_log_sum hm {p}

lemma diffLog_gridField_pow (m : ℕ) [NeZero m] (k : ℕ)
    (p : Nat.Primes) (prime : ¬ p.val ∣ m) :
    diffLog (gridField E (m ^ k)) p ≤
      log p.val - log ‖(finrank ℚ (gridField E m) : Cp p)‖ := by
  apply PadTrace.diff_bound.trans
  obtain ⟨t,h⟩ := finrank_gridField_pow_dvd E m k
  have d := cp_norm_nat_dvd h p
  rw [Nat.cast_mul, Nat.cast_pow, norm_mul, norm_pow,
    cp_norm_nat_unit.mpr prime, one_pow, mul_one] at d
  apply sub_le_sub_left (log_le_log _ d)
  exact norm_pos_iff.mpr (Nat.cast_ne_zero.mpr finrank_pos.ne')

lemma log_finrank_gridField_le (m : ℕ) [NeZero m] :
    log (finrank ℚ (gridField E m)) ≤ 4 * log m := by
  have h := log_le_log (Nat.cast_pos.mpr finrank_pos)
    (Nat.cast_le.mpr (finrank_gridField_le E m))
  rwa [Nat.cast_pow, log_pow, Nat.cast_ofNat] at h

lemma localDiff_gridField_pow [Pads] (m : ℕ) [NeZero m] (k : ℕ)
    {p : Nat.Primes} (e : Pad p) (prime : ¬ p.val ∣ m) :
    localDiff (gridField E (m ^ k)) e ≤ log p.val + 4 * log m := by
  rw [Pads.localDiff_galois]
  apply (diffLog_gridField_pow E m k p prime).trans
  rw [sub_eq_add_neg]
  gcongr
  exact (neg_log_cp_norm_nat finrank_pos.ne' _).trans (log_finrank_gridField_le E m)

/-- Pay for ramifying primes outside S by a single integer. -/
lemma rdLog_bound (K : Type) [Field K] [NumberField K] [IsGalois ℚ K]
    (S : Finset Nat.Primes) (m : ℕ) [NeZero m]
    (h : ∀ p ∉ S, ¬ p.val ∣ m → Unram K p) :
    rdLog K ≤ log (finrank ℚ K) + (∑ p ∈ S, log p.val) + log m := by
  classical
  obtain ⟨U,hU⟩ := out_finset (cofinite_nat_unit (NeZero.ne m))
  let T := (U \ S).filter fun p => p.val ∣ m
  have hd : Disjoint S T := Finset.disjoint_left.mpr fun p hp hT =>
    (Finset.mem_sdiff.mp (Finset.mem_filter.mp hT).1).2 hp
  have hu : ∀ p ∉ S ∪ T, Unram K p := by
    intro p hp
    have hs : p ∉ S := fun hs => hp (Finset.mem_union_left _ hs)
    refine h p hs fun d => hp (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨?_,hs⟩,d⟩))
    exact by_contra fun n => cp_norm_nat_unit.mp (hU p n) d
  apply (PadTrace.rd_bound _ hu).trans
  rw [Finset.sum_union hd, ← add_assoc]
  gcongr
  apply le_trans _ (PadTrace.nat_log_sum (NeZero.ne m) T)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun p hp => ?_
  have b := cp_norm_nat_dvd (Finset.mem_filter.mp hp).2 p
  rw [cp_norm_p] at b
  have l := log_le_log (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (NeZero.ne m))) b
  rw [log_inv] at l
  exact le_neg.mpr l

lemma rdLog_gridField [Pads] (S : Finset Nat.Primes)
    (good : ∀ p ∉ S, E.Good p) (m : ℕ) [NeZero m] :
    rdLog (gridField E m) ≤ (∑ p ∈ S, log p.val) + 5 * log m := by
  apply (rdLog_bound _ S m (fun p hp => unram_gridField (good p hp))).trans
  linarith only [log_finrank_gridField_le E m]

end OAI.NumberTheory.ShaFiniteness
