module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Gather
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Helm
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Size

/-!
# Depth schedule

One pass visits each tack once, following `Helm.walk`.
A station (turn visiting k) has `k.taps` digit edits.
The `report` depths for each tack decay slowly through
the pass to pay for editing losses; at k's turn, k jumps.
Depths `reserve` needed during k's turn track this
slow decay but have very high value at k, coming
from a Frobenius lap.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Escape Bands Classical

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p}

namespace Tack

variable (k r : l.Tack)

abbrev fieldSize (k : l.Tack) := p.val ^ l.lap k.e

/-- Twist depth amplification from k to r in an orbit. -/
def amp (k r : l.Tack) : ℝ := (p.val : ℝ) ^ k.hops r

/-- Pressure, like amp but resetting at k to the value on entry. -/
def press (k r : l.Tack) : ℕ := if r = k then k.fieldSize else p.val ^ k.hops r

lemma prime_size : (p.val : ℝ) ≤ k.fieldSize := by
  exact_mod_cast Nat.le_self_pow (l.lap_pos k.e).ne' p.val

lemma size_two : (2:ℝ) ≤ k.fieldSize :=
  le_trans (by exact_mod_cast p.prop.two_le) k.prime_size

lemma size_pos : 0 < (k.fieldSize:ℝ) := by linarith [k.size_two]

lemma press_self : k.press k = k.fieldSize := by simp [press]

lemma amp_one : 1 ≤ k.amp r := one_le_pow₀ (by exact_mod_cast p.prop.pos)

lemma amp_press : k.amp r ≤ k.press r := by
  unfold press amp; split
  · subst r; rw [hops_self, pow_zero]; linarith [k.size_two]
  · exact_mod_cast le_rfl

lemma press_le : (k.press r : ℝ) ≤ k.fieldSize := by
  unfold press; split
  · exact le_rfl
  have : k.hops r ≤ l.lap k.e := by
    rw [hops]; split
    · exact le_rfl
    · exact (l.bearing_lt ..).le
  exact_mod_cast Nat.pow_le_pow_right p.prop.pos this

lemma press_small (n : r ≠ k) (m : k.i = false → r ≠ k.aft) :
    (k.press r : ℝ) * p.val ≤ k.fieldSize := by
  rw [press, ite_eq_right n]
  exact_mod_cast (pow_succ p.val _).symm.le.trans
    (Nat.pow_le_pow_right p.prop.pos (k.hops_lt r m))

lemma amp_twist (q : k.quay = r.quay) :
    k.amp r.aft * (p.val:ℝ)^r.twist = k.press r := by
  rw [amp, ← pow_add, press]; split
  · subst r; simp [fieldSize, hops_lap]
  · rw [hops_add q (by assumption)]; simp

lemma amp_big (m : k.i = false) (q : k.quay = r.quay) (n : r ≠ k) :
    (p.val : ℝ) ≤ k.amp r := by
  have : 0 < k.hops r := by
    rw [hops]; split
    · exact l.lap_pos _
    rename_i h
    by_contra! h'
    have e := (l.bearing_iter q).symm
    rw [Nat.eq_zero_of_le_zero h', Function.iterate_zero_apply] at e
    rcases k with ⟨_, _|_⟩ <;> rcases r with ⟨_, _|_⟩ <;> simp_all [aft]
  rw [amp]; exact_mod_cast Nat.le_self_pow this.ne' _

abbrev bands (k : l.Tack) := std S.n k.i
abbrev Keys (k : l.Tack) := k.bands.Root
abbrev taps (k : l.Tack) := S.digits * Nat.card k.Keys

lemma taps_pos : 0 < k.taps := by
  have hn := S.hn
  have : Nonempty k.Keys := by
    let i : Fin S.n := ⟨0, by omega⟩
    let j : Fin S.n := ⟨1, by omega⟩
    rcases k with ⟨_, _|_⟩
    · refine ⟨⟨(j, i), ?_⟩⟩
      simp [bands, wt_std, i, j]; split_ifs <;> omega
    · refine ⟨⟨(i, j), ?_⟩⟩
      simp [bands, wt_std, i, j]; split_ifs <;> omega
  exact mul_pos ((Nat.zero_le _).trans_lt S.digits_bound) Nat.card_pos

def potential (k : l.Tack) : ℝ := if k.i then S.swing else 8

lemma potential_ge : 8 ≤ k.potential := by
  rw [potential]; split
  · exact le_trans (by norm_num) S.swing_ge
  · exact le_rfl

lemma potential_le : k.potential ≤ S.swing := by
  rw [potential]; split
  · exact le_rfl
  · exact le_trans (by norm_num) S.swing_ge

def weight (r : l.Tack) (D : Finset l.Tack) : ℝ :=
  if r ∈ D then r.potential else 1

lemma weight_one (D) : 1 ≤ r.weight D := by
  rw [weight]; split
  · exact le_trans (by norm_num) r.potential_ge
  · exact le_rfl

lemma weight_le (D) : r.weight D ≤ S.swing := by
  rw [weight]; split
  · exact r.potential_le
  · exact le_trans (by norm_num) S.swing_ge

end Tack

def tick (D : Finset l.Tack) := ∑ r ∈ D, r.taps

lemma tick_le (D : Finset l.Tack) : tick D ≤ S.rounds := by
  have hc : D.card ≤ S.spanCost * 2 := by
    let := Fintype.ofFinite l.Tack
    refine (D.card_le_univ).trans ?_
    rw [← Nat.card_eq_fintype_card, Tack.card]
    exact Nat.mul_le_mul_right _ (by unfold spanCost; omega)
  calc
    _ ≤ ∑ _r ∈ D, S.digits * S.spanCost^2 := Finset.sum_le_sum fun r _ =>
        Nat.mul_le_mul_left _ (by
          rw [Nat.card_eq_fintype_card]
          exact card_root.trans (Nat.pow_le_pow_left (by unfold spanCost; omega) _))
    _ = D.card * (S.digits * S.spanCost^2) := by simp
    _ ≤ S.spanCost * S.spanCost * (S.spanCost * S.spanCost * S.spanCost^2) := by
        rw [digits]; gcongr
        · exact hc.trans (Nat.mul_le_mul_left _ ((by decide : 2 ≤ 512).trans S.span_bound))
        · exact (by decide : 8 ≤ 512).trans S.span_bound
    _ = _ := by rw [rounds]; ring

/-- Pass scale d = μ²/h, with μ price and h target. -/
structure Pass (l : S.Scope p) where
  strong : S.Strong p
  h : ℝ
  μ : ℝ
  d : ℝ
  μpos : 0 < μ
  dpos : 0 < d
  μle : μ ≤ h
  dle : d ≤ h
  curve : d*h = μ^2

namespace Pass

variable (P : Pass l)

def slip : ℝ := P.d / 2

lemma slip_pos : 0 < P.slip := half_pos P.dpos
lemma hpos : 0 < P.h := P.dpos.trans_le P.dle

def bar (n : ℕ) : ℝ := P.d - n * (P.slip / S.rounds)

lemma bar_zero : P.bar 0 = P.d := by simp [bar]

lemma slip_bar {n} (hn : n ≤ S.rounds) : P.slip ≤ P.bar n := by
  have b : (n:ℝ) * (P.slip / S.rounds) ≤ P.slip := by
    rw [← mul_div_assoc, div_le_iff₀ S.rounds_pos, mul_comm]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) P.slip_pos.le
  unfold bar; unfold slip at *; linarith

lemma bar_le (n) : P.bar n ≤ P.d := sub_le_self _ <|
  mul_nonneg (by simp) (div_nonneg P.slip_pos.le S.rounds_pos.le)

def report (D : Finset l.Tack) (r : l.Tack) : ℝ := r.weight D * P.bar (tick D)

lemma report_empty (r) : P.report ∅ r = P.d := by
  simp [report, Tack.weight, tick, bar_zero]

lemma report_high {r : l.Tack} {D} (hr : r ∈ D) :
    4 * P.d ≤ P.report D r := by
  rw [report, Tack.weight, ite_eq_left hr, show 4*P.d = 8*P.slip by unfold slip; ring]
  exact mul_le_mul r.potential_ge (P.slip_bar (tick_le D)) P.slip_pos.le
    (by linarith [r.potential_ge])

lemma slip_report (D r) : P.slip ≤ P.report D r :=
  (le_mul_of_one_le_left P.slip_pos.le (r.weight_one D)).trans <|
    mul_le_mul_of_nonneg_left (P.slip_bar (tick_le D)) (zero_le_one.trans (r.weight_one D))

lemma report_le (D r) : P.report D r ≤ S.swing * P.d :=
  mul_le_mul (r.weight_le D) (P.bar_le _) (P.slip_pos.le.trans (P.slip_bar (tick_le D)))
    S.swing_pos.le

lemma swing_twist : S.swing * P.d ≤ p.val * P.slip := by
  unfold slip; linarith [mul_le_mul_of_nonneg_right P.strong.swing_lin P.dpos.le,
    mul_pos S.swing_pos P.dpos]

lemma report_tide {w : l.Helm} {D} (c : w.Course D) :
    Raft.Tide (P.report D) := by
  refine ⟨fun r => P.slip_pos.trans_le (P.slip_report D r), ?_⟩
  rintro ⟨e, _|_⟩
  · simp [Tack.twist, Tack.aft]
    refine mul_le_mul_of_nonneg_right ?_ (P.slip_pos.le.trans (P.slip_bar (tick_le D)))
    by_cases m : (⟨e, false⟩ : l.Tack) ∈ D
    · simp [Tack.weight, m, c.pair _ m, Tack.potential]
      exact le_trans (by norm_num) S.swing_ge
    · rw [Tack.weight, ite_eq_right m]
      exact Tack.weight_one ..
  · simp [Tack.twist]
    exact ((P.report_le D _).trans P.swing_twist).trans
      (mul_le_mul_of_nonneg_left (P.slip_report ..) (by simp))

def aux (n : ℕ) := if n = 0 then P.d else 4*P.d

lemma aux_pos (n) : 0 < P.aux n := by
  rw [aux]; split
  · exact P.dpos
  · exact mul_pos (by norm_num) P.dpos

lemma aux_high {D : Finset l.Tack} (all : ∀ k, k ∈ D) :
    P.aux (tick D) = 4*P.d := by
  have h : 0 < tick D :=
    Finset.sum_pos (fun r _ => r.taps_pos) ⟨_, all (Classical.ofNonempty)⟩
  rw [aux, ite_eq_right h.ne']

end Pass

structure Turn (l : S.Scope p) extends Pass l where
  w : l.Helm
  D : Finset l.Tack
  k : l.Tack
  course : w.Course D
  here : w.Here k
  fresh : k ∉ D

namespace Turn

variable (b : l.Turn)

abbrev more := insert b.k b.D
abbrev now (n : ℕ) := tick b.D + n
abbrev pre := b.report b.D
abbrev goal := b.report b.more

lemma pre_tide : Raft.Tide b.pre := b.report_tide b.course

lemma goal_tide : Raft.Tide b.goal :=
  b.report_tide (b.course.advance b.here b.fresh)

lemma end_tick : b.now b.k.taps = tick b.more := by
  simp [now, tick, more, b.fresh, add_comm]

lemma now_le {n} (hn : n ≤ b.k.taps) : b.now n ≤ S.rounds :=
  (Nat.add_le_add_left hn _).trans (b.end_tick.le.trans (tick_le _))

/-- Dial fitting depth. -/
def reach := b.k.potential * b.d

lemma reach_le : b.reach ≤ S.swing * b.d :=
  mul_le_mul_of_nonneg_right b.k.potential_le b.dpos.le

lemma aux_reach (n) : b.aux n ≤ b.reach := by
  have := mul_le_mul_of_nonneg_right b.k.potential_ge b.dpos.le
  rw [reach, Pass.aux]; split <;> linarith [b.dpos]

lemma reach_pos : 0 < b.reach := (b.aux_pos 0).trans_le (b.aux_reach _)

include b in
private lemma swing_p : S.swing ≤ (p.val:ℝ) := by
  linarith [b.strong.swing_lin, S.swing_pos]

lemma goal_amp {r : l.Tack} (q : b.k.quay = r.quay) :
    b.goal r ≤ b.k.amp r * b.reach := by
  rw [reach, ← mul_assoc]
  refine mul_le_mul ?_ (b.bar_le _) (b.slip_pos.le.trans (b.slip_bar (tick_le _)))
    (mul_nonneg (zero_le_one.trans (b.k.amp_one r)) (by linarith [b.k.potential_ge]))
  by_cases n : r = b.k
  · subst r
    rw [Tack.weight, ite_eq_left (Finset.mem_insert_self ..)]
    exact le_mul_of_one_le_left (by linarith [b.k.potential_ge]) (b.k.amp_one _)
  refine (r.weight_le _).trans ?_
  cases i : b.k.i
  · rw [Tack.potential]; simp [i]; linarith [b.swing_p, b.k.amp_big r i q n, S.swing_pos]
  · rw [Tack.potential, ite_eq_left i]
    exact le_mul_of_one_le_left S.swing_pos.le (b.k.amp_one _)

def load (r : l.Tack) := if r = b.k then (p.val:ℝ) else r.weight b.D

lemma load_one (r) : 1 ≤ b.load r := by
  rw [load]; split
  · exact_mod_cast p.prop.pos
  · exact r.weight_one _

/-- Required depth of seam perturbation after n taps. -/
def reserve (n : ℕ) (r : l.Tack) := b.load r * b.bar (b.now n)

lemma slip_reserve {n} (hn : n ≤ b.k.taps) (r) :
    b.slip ≤ b.reserve n r :=
  (le_mul_of_one_le_left b.slip_pos.le (b.load_one r)).trans
    (mul_le_mul_of_nonneg_left (b.slip_bar (b.now_le hn)) (zero_le_one.trans (b.load_one _)))

lemma init_other {r} (n : r ≠ b.k) : b.reserve 0 r = b.pre r := by
  rw [reserve, load, ite_eq_right n]; rfl

lemma init_here : b.reserve 0 b.k ≤ b.k.fieldSize * b.pre b.k := by
  rw [reserve, load, ite_eq_left rfl, pre, Pass.report, Tack.weight, ite_eq_right b.fresh, one_mul]
  exact mul_le_mul_of_nonneg_right b.k.prime_size (b.slip_pos.le.trans (b.slip_bar (tick_le _)))

lemma goal_reserve (r) : b.goal r ≤ b.reserve b.k.taps r := by
  rw [reserve, b.end_tick]
  refine mul_le_mul_of_nonneg_right ?_ (b.slip_pos.le.trans (b.slip_bar (tick_le _)))
  rw [load]; split
  · exact (r.weight_le _).trans b.swing_p
  · rename_i n
    simp [Tack.weight, more, n]

private lemma share : 32 * (S.rounds:ℝ) * b.k.potential ≤ p.val :=
  calc
    _ ≤ S.swing * S.swing :=
      mul_le_mul (by rw [swing]; gcongr; norm_num) b.k.potential_le
        (by linarith [b.k.potential_ge]) S.swing_pos.le
    _ ≤ _ := by linarith [b.strong.swing_sq, sq_nonneg S.swing]

private lemma discount (r) :
    32 * (S.rounds:ℝ) * b.k.potential * b.k.press r ≤ b.load r * b.k.fieldSize := by
  by_cases n : r = b.k
  · rw [load, ite_eq_left n, n, Tack.press_self]
    exact mul_le_mul_of_nonneg_right b.share (by simp)
  by_cases h : b.k.i = false ∧ r = b.k.aft
  · rcases h with ⟨i, rfl⟩
    refine mul_le_mul ?_ (b.k.press_le _) (by simp) (zero_le_one.trans (b.load_one _))
    rw [load, ite_eq_right n, Tack.weight, ite_eq_left (b.course.mate b.here i)]
    simp [Tack.potential, Tack.aft_i, i, swing]; linarith [S.rounds_pos]
  refine (mul_le_mul_of_nonneg_right b.share (by simp)).trans ?_
  rw [mul_comm]
  exact (b.k.press_small r n (by tauto)).trans (le_mul_of_one_le_left (by simp) (b.load_one _))

lemma drop (n r) :
    (8*b.k.press r:ℝ) * (2*b.reach) ≤
      b.k.fieldSize * (b.reserve n r - b.reserve (n+1) r) := by
  apply le_of_mul_le_mul_right _ S.rounds_pos
  calc
    _ = 32 * (S.rounds:ℝ) * b.k.potential * b.k.press r * b.slip := by
      rw [reach, Pass.slip]; ring
    _ ≤ b.load r * b.k.fieldSize * b.slip :=
      mul_le_mul_of_nonneg_right (b.discount r) b.slip_pos.le
    _ = _ := by
      unfold reserve now Pass.bar; push_cast
      field_simp [S.rounds_pos.ne']; ring

lemma reserve_dec (n r) : b.reserve (n+1) r ≤ b.reserve n r :=
  sub_nonneg.mp ((mul_nonneg_iff_of_pos_left b.k.size_pos).mp
    ((mul_nonneg (by positivity) (mul_nonneg (by norm_num) b.reach_pos.le)).trans
      (b.drop n r)))

end Turn
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
