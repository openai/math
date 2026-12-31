module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Temperature

/-!
# Shear matrix calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

namespace Coil

variable (C : T.Coil)

private lemma approx_none {i : T.Row} (hi : feed i = none) (n : ℕ) (j : T.Row) :
    C.approx n i j = Coat C i j := by
  cases n <;> simp [approx, hi]

private lemma approx_stable {n : ℕ} {i : T.Row} (hn : T.level i.1 ≤ n) (j : T.Row) :
    C.approx (n+1) i j = C.approx n i j := by
  induction n generalizing i with
  | zero =>
    cases hi : feed i
    · rw [C.approx_none hi, C.approx_none hi]
    · obtain rfl := feed_eq_some.mp hi
      exact absurd hn (Nat.not_succ_le_zero _)
  | succ n ih =>
    cases hi : feed i with
    | none => rw [C.approx_none hi, C.approx_none hi]
    | some e =>
      obtain rfl := feed_eq_some.mp hi
      rw [approx, show C.approx (n+1) e.dst j = _ from approx.eq_2 .., hi]
      simpa only using congrArg (fun x => Coat C e.dst j + C.ins e * x)
        (ih (Nat.lt_succ_iff.mp (e.src_lt.trans_le hn)))

lemma mat_none {i : T.Row} (hi : feed i = none) (j : T.Row) :
    C.mat i j = Coat C i j :=
  approx_none C hi _ j

lemma mat_dst (e : T.Edge) (j : T.Row) :
    C.mat e.dst j = Coat C e.dst j + C.ins e * C.mat e.src j := by
  simp only [mat, Matrix.of_apply]
  rw [← C.approx_stable (level_le _) j, approx, e.feed_dst]

lemma coat_ne {i j : T.Row} (h : Coat C i j ≠ 0) :
    i = j ∨ (∃ hp, i = (i.1, T.right hp) ∧ j = (i.1, T.left) ∧
      Coat C i j = C.normal i.1) := by
  by_cases hij : i = j
  · exact .inl hij
  right
  rcases i with ⟨q, l⟩
  rcases lane_cases l with rfl|⟨hp, rfl⟩
  · simp [Coat, hij] at h
  · have hj : j = (q, T.left) := by
      by_contra hj; simp [Coat, hij, hj] at h
    exact ⟨hp, rfl, hj, by rw [Coat, ite_eq_right hij]; simp [hj]⟩

lemma coat_levels {i j : T.Row} (h : Coat C i j ≠ 0) : T.level j.1 = T.level i.1 := by
  rcases C.coat_ne h with rfl|⟨_, _, rfl, _⟩ <;> rfl

lemma mat_zero {i j : T.Row} (h : T.level i.1 < T.level j.1) : C.mat i j = 0 := by
  induction hlevel : T.level i.1 using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have h0 : Coat C i j = 0 :=
      not_ne_iff.mp fun hn => h.ne (C.coat_levels hn).symm
    cases hi : feed i with
    | none => rw [C.mat_none hi, h0]
    | some e =>
      obtain rfl := feed_eq_some.mp hi
      rw [C.mat_dst, h0, ih _ (e.src_lt.trans_eq hlevel) (e.src_lt.trans h) rfl,
        mul_zero, zero_add]

lemma mat_eq_coat {i j : T.Row} (h : T.level j.1 = T.level i.1) : C.mat i j = Coat C i j := by
  cases hi : feed i with
  | none => exact C.mat_none hi j
  | some e =>
    obtain rfl := feed_eq_some.mp hi
    rw [C.mat_dst, C.mat_zero (e.src_lt.trans_eq h.symm), mul_zero, add_zero]

@[simp] lemma mat_diag (i : T.Row) : C.mat i i = 1 := by
  rw [C.mat_eq_coat rfl]
  have h : ¬ (i.2.val ∧ i = (i.1, T.left)) := by
    rintro ⟨h, hi⟩; rw [hi] at h; cases h
  simp only [Coat, ite_eq_right h, ite_true, add_zero]

lemma mat_levels {i j : T.Row} (h : C.mat i j ≠ 0) : T.level j.1 ≤ T.level i.1 :=
  le_of_not_gt (fun hlt => h (C.mat_zero hlt))

lemma mat_tier {i j : T.Row} (hne : i ≠ j) (h : C.mat i j ≠ 0) : T.tier j < T.tier i := by
  rcases (C.mat_levels h).lt_or_eq with hlt|heq
  · exact tier_lt hlt
  · rw [C.mat_eq_coat heq] at h
    obtain ⟨_, hi, rfl, _⟩ := (C.coat_ne h).resolve_left hne
    rw [hi]
    simp [tier]

/-- A multiplicative invariant of allowed shear entries, oriented
(destination, source, coefficient), extends to all nonzero entries. -/
lemma mat_invariant (P : T.Row → T.Row → ℚ → Prop) (refl : ∀ i, P i i 1)
    (normal : ∀ hp q, C.normal q ≠ 0 → P (q, T.right hp) (q, T.left) (C.normal q))
    (ins : ∀ e, C.ins e ≠ 0 → P e.dst e.src (C.ins e))
    (mul : ∀ {i j k a b}, P i k a → P k j b → P i j (a*b))
    {i j} (h : C.mat i j ≠ 0) : P i j (C.mat i j) := by
  induction hn : T.level i.1 using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases heq : T.level j.1 = T.level i.1
    · by_cases hij : i = j
      · subst i; rw [C.mat_diag]; exact refl j
      rw [C.mat_eq_coat heq] at h ⊢
      obtain ⟨_, hi, rfl, hc⟩ := (C.coat_ne h).resolve_left hij
      rw [hc, hi]
      exact normal _ _ (hc ▸ h)
    have h0 : Coat C i j = 0 := not_ne_iff.mp fun hc => heq (C.coat_levels hc)
    cases hi : feed i with
    | none => rw [C.mat_none hi, h0] at h; contradiction
    | some e =>
      obtain rfl := feed_eq_some.mp hi
      rw [C.mat_dst, h0, zero_add] at h ⊢
      exact mul (ins _ (left_ne_zero_of_mul h))
        (ih _ (e.src_lt.trans_eq hn) (right_ne_zero_of_mul h) rfl)

/-! ### Splitting early and late -/

def bottom (L : ℕ) : T.Coil where
  ins e := if e.path.length < L then 0 else C.ins e
  normal q := if T.level q ≤ L then 0 else C.normal q

lemma top_full : C.top T.N = C := by
  unfold top
  simp only [Edge.short, level_le, ite_true]

variable (L : ℕ)

private lemma mat_idle {i}
    (h1 : C.normal i.1 = 0) (h2 : ∀ e : T.Edge, i = e.dst → C.ins e = 0)
    (j) : C.mat i j = if i = j then 1 else 0 := by
  have : Coat C i j = if i = j then 1 else 0 := by simp [Coat, h1]
  rw [←this]
  cases hi : feed i
  · exact C.mat_none hi j
  · obtain rfl := feed_eq_some.mp hi
    rw [C.mat_dst, h2 _ rfl, zero_mul, add_zero]

lemma top_inactive {i : T.Row} (hi : ¬ T.level i.1 ≤ L) (j) :
    (C.top L).mat i j = if i=j then 1 else 0 := by
  refine mat_idle _ (ite_eq_right hi) ?_ j
  rintro e rfl
  exact ite_eq_right hi

lemma bottom_inactive {i : T.Row} (hi : T.level i.1 ≤ L) (j) :
    (C.bottom L).mat i j = if i=j then 1 else 0 := by
  refine mat_idle _ (ite_eq_left hi) ?_ j
  rintro e rfl
  exact ite_eq_left hi

lemma top_active {i : T.Row} (hi : T.level i.1 ≤ L) (j) :
    (C.top L).mat i j = C.mat i j := by
  induction hn : T.level i.1 using Nat.strong_induction_on generalizing i with
  | h n ih =>
    have hc : Coat (C.top L) i j = Coat C i j := by simp [Coat, top, hi]
    cases hf : feed i with
    | none => rw [mat_none _ hf, mat_none _ hf, hc]
    | some e =>
      obtain rfl := feed_eq_some.mp hf
      rw [mat_dst, mat_dst, hc, ih _ (e.src_lt.trans_eq hn) (e.src_lt.le.trans hi) rfl,
          show (C.top L).ins e = C.ins e from ite_eq_left hi]

lemma split : (C.bottom L).mat * (C.top L).mat = C.mat := by
  ext i j
  rw [Matrix.mul_apply]
  induction hn : T.level i.1 using Nat.strong_induction_on generalizing i with
  | h n ih =>
    by_cases hi : T.level i.1 ≤ L
    · simpa [C.bottom_inactive L hi] using C.top_active L hi j
    have hc (k) : Coat (C.bottom L) i k = Coat C i k := by simp [Coat, bottom, hi]
    have hs : ∑ k, Coat (C.bottom L) i k * (C.top L).mat k j = Coat C i j := by
      calc
        _ = ∑ k, Coat C i k * (if k = j then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hc]
          by_cases hk : Coat C i k ≠ 0
          · rw [C.top_inactive L ((C.coat_levels hk).symm ▸ hi)]
          · simp [not_ne_iff.mp hk]
        _ = _ := by simp
    cases hf : feed i with
    | none =>
      simpa only [mat_none _ hf] using hs
    | some e =>
      obtain rfl := feed_eq_some.mp hf
      simp only [mat_dst, add_mul, mul_assoc, Finset.sum_add_distrib]
      rw [hs, ← Finset.mul_sum,
        ih _ (e.src_lt.trans_eq hn) _ rfl,
        show (C.bottom L).ins e = C.ins e from ite_eq_right hi]

lemma top_levels {i j} (hne : i ≠ j) (h : (C.top L).mat i j ≠ 0) :
    T.level i.1 ≤ L ∧ T.level j.1 ≤ L := by
  by_cases hi : T.level i.1 ≤ L
  · exact ⟨hi, ((C.top L).mat_levels h).trans hi⟩
  rw [C.top_inactive L hi, ite_eq_right hne] at h
  contradiction

/-- The late brush preserves ties of the early slate (unpaired). -/
lemma bottom_temp (D : T.Dial) (hp : T.pair = false)
    {i j} (h : (C.bottom L).mat i j ≠ 0) : temp (narrow D L) i = temp (narrow D L) j := by
  refine (C.bottom L).mat_invariant (fun i j _ => temp (narrow D L) i = temp (narrow D L) j)
    (fun _ => rfl) ?_ ?_ Eq.trans h
  · intro ht; simp [hp] at ht
  · intro e he
    rw [← sub_eq_zero, e.temp_dst_sub]
    exact ite_eq_right fun hlt => he (ite_eq_left hlt)

end Coil
end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

/-! ## Physical insertion shears -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

/-- Exponent of carrier relative to node-normalized coordinates. -/
def turn (T : MeterTree) : T.Path → ℤ
  | [] => 0
  | none :: w => T.turn w + T.b
  | some _ :: _ => -1

def Edge.twist (e : T.Edge) : ℤ :=
  -T.turn e.path - (e.slot.val + 1 - (T.b : ℤ))

def loom (T : MeterTree) (p : ℕ) (a : T.Pool → ℚ) : T.Coil where
  ins e := (p:ℚ)^e.twist
  normal := a

lemma turn_bound (l : T.Lane) (w : T.Path) :
    -1 ≤ T.turn w ∧ T.turn w ≤ T.b * ((w.length:ℤ) - T.level (T.carry l w).1) := by
  induction w with
  | nil => simp [turn]
  | cons i w ih =>
    cases i with
    | none =>
      rw [turn, carry_none, List.length_cons, Nat.cast_add, Nat.cast_one,
        add_sub_right_comm, mul_add, mul_one]
      omega
    | some j =>
      rw [turn]
      refine ⟨le_rfl, le_trans (by decide : (-1:ℤ) ≤ 0)
        (mul_nonneg (Int.natCast_nonneg _) (sub_nonneg.mpr ?_))⟩
      exact_mod_cast level_carry _ _

lemma Edge.twist_bound (e : T.Edge) :
    |e.twist| ≤ (T.b : ℤ) * ((T.level e.dst.1 : ℤ) - T.level e.src.1) := by
  have hm := level_carry e.lane e.path
  have ht := turn_bound e.lane e.path
  have hj : e.slot.val < 2*T.b := e.slot.isLt
  have hn := mul_nonneg (Int.natCast_nonneg T.b) (sub_nonneg.mpr (Int.ofNat_le.mpr hm))
  simp only [Edge.dst, Edge.src, level_some, Nat.cast_add, Nat.cast_one]
  rw [add_sub_right_comm, mul_add, mul_one]
  rw [abs_le]
  unfold Edge.twist
  omega

variable (p : ℕ)

/-- A pure power of p with bounded exponent. -/
def Bound (K : ℤ) (a : ℚ) : Prop :=
  ∃ n : ℤ, |n| ≤ K ∧ a = (p:ℚ)^n

def StepBound (K : ℤ) (i j : T.Row) (a : ℚ) : Prop :=
  Bound p (K * ((T.tier i:ℤ) - T.tier j)) a

structure Clean (K : ℤ) (C : T.Coil) : Prop where
  normal (hp : T.pair = true) (q : T.Pool) (hne : C.normal q ≠ 0) :
    StepBound p K (q, T.right hp) (q, T.left) (C.normal q)
  ins (e : T.Edge) (hne : C.ins e ≠ 0) :
    StepBound p K e.dst e.src (C.ins e)

variable {p} {K : ℤ} {C : T.Coil}

lemma Clean.mat (hp : p ≠ 0) (h : Clean p K C) {i j} (hne : C.mat i j ≠ 0) :
    StepBound p K i j (C.mat i j) := by
  refine C.mat_invariant _ ?_ h.normal h.ins ?_ hne
  · exact fun _ => ⟨0, by simp, by simp⟩
  rintro i j k _ _ ⟨n, hn, rfl⟩ ⟨m, hm, rfl⟩
  refine ⟨n+m, ?_, (zpow_add₀ (by exact_mod_cast hp) _ _).symm⟩
  have ht := (abs_add_le n m).trans (add_le_add hn hm)
  rwa [←mul_add, sub_add_sub_cancel] at ht

lemma loom_clean (hk : (T.b : ℤ) ≤ K) {a : T.Pool → ℚ}
    (ha : T.pair = true → ∀ q, a q ≠ 0 → Bound p K (a q)) :
    Clean p K (T.loom p a) where
  normal hp q hne := by
    simpa [StepBound, tier, loom] using ha hp q hne
  ins e _ := by
    refine ⟨e.twist, e.twist_bound.trans ?_, rfl⟩
    have := e.src_lt
    unfold tier
    have h : e.dst.2 = e.src.2 := rfl
    rw [h]
    refine mul_le_mul hk ?_ ?_ ?_ <;> omega

lemma Clean.top (h : Clean p K C) (L : ℕ) : Clean p K (C.top L) := by
  constructor
  · intro hp q
    dsimp [Coil.top]
    split
    · exact h.normal hp q
    · simp
  · intro e
    dsimp [Coil.top]
    split
    · exact h.ins e
    · simp

lemma Clean.bottom (h : Clean p K C) (L : ℕ) : Clean p K (C.bottom L) := by
  constructor
  · intro hp q
    dsimp [Coil.bottom]
    split
    · simp
    · exact h.normal hp q
  · intro e
    dsimp [Coil.bottom]
    split
    · simp
    · exact h.ins e

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
