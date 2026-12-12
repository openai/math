module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympTools

/-!
# Additive comparison in asymptotic estimates

Same ultrafilter, indexing convention and cuts as in Basic.

For additive comparisons use `≲` for non-strict and `≲≲` for strict. Some translations for
a growing scale s (`Large s`):

* `x ≲[base] y` : x ≤ y + O(1)
* `x ≲≲[base] y` : y − x → +∞
* `x ≲[little s] y` : x ≤ y + o(s)
* `x ≲≲[little s] y` : x + Ω(s) ≤ y
* `x ≈[little s] y` : x = y + o(s)
* `x ≪[little s] y` : |x| ≤ exp(o(s)) |y|
* `Split x y` : growing and x = o(y)
* `Gap x y` : growing and log x = o(log y)

Similarly for `big` (O(s) losses). Note the difference with the cuts
`subpower s`, `power s`, which use losses o(log s), O(log s) respectively.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra

open Filter Real

/-- Additive comparison modulo losses from the cut `C`. -/
def ModLE (C : Cut) (x y : Fam ℝ) : Prop :=
  C.OK (x-y)

scoped notation:50 x:51 " ≲[" C "] " y:51 => ModLE C x y

/-- Strict additive comparison modulo `C`. -/
def ModLT (C : Cut) (x y : Fam ℝ) : Prop :=
  ¬ y ≲[C] x

/-- Equality modulo `C`. -/
def ModEq (C : Cut) (x y : Fam ℝ) : Prop :=
  x ≲[C] y ∧ y ≲[C] x

scoped notation:50 x:51 " ≲≲[" C "] " y:51 => ModLT C x y
scoped notation:50 x:51 " ≈[" C "] " y:51 => ModEq C x y

/-- Losses o(s), for growing s. -/
abbrev little (s : Fam ℝ) := subpower (exp s)

/-- Losses O(s), for growing s. -/
abbrev big (s : Fam ℝ) := power (exp s)

/-- A split between scales, i.e. both grow but the first is little-o of the second. -/
structure Split (s t : Fam ℝ) : Prop where
  left : Large s
  right : Large t
  le : big s ≤ little t

variable {C D : Cut} {x y z s t : Fam ℝ}

/-! ## Comparison -/

theorem ModLE.mono (h : x ≲[C] y) (h' : C ≤ D) : x ≲[D] y :=
  h' _ h

theorem ModLE.of_le (h : Ev (x ≤ y)) : x ≲[C] y :=
  C.of_nonpos (h.mono fun _ hi => sub_nonpos.mpr hi)

theorem ModLE.refl (x : Fam ℝ) : x ≲[C] x :=
  .of_le (always le_rfl)

theorem ModLE.trans (h : x ≲[C] y) (h' : y ≲[C] z) : x ≲[C] z :=
  Cut.congr (always (sub_add_sub_cancel ..)) (C.add h h')

theorem ModLE.total (C : Cut) (x y : Fam ℝ) : x ≲[C] y ∨ y ≲[C] x :=
  (ev_or.mp (always (le_total x y))).imp of_le of_le

theorem modLE_zero : x ≲[C] 0 ↔ C.OK x := by
  simp only [ModLE, sub_zero]

theorem ModLT.mono (h : x ≲≲[D] y) (h' : C ≤ D) : x ≲≲[C] y :=
  fun he => h (he.mono h')

theorem ModLT.le (h : x ≲≲[C] y) : x ≲[C] y :=
  (ModLE.total C x y).resolve_right h

theorem ModLT.lt (h : x ≲≲[C] y) : Ev (x < y) :=
  (Cut.not_ok_pos h).mono fun _ hi => sub_pos.mp hi

theorem ModLT.trans_le (h : x ≲≲[C] y) (h' : y ≲[C] z) : x ≲≲[C] z :=
  fun he => h (h'.trans he)

theorem ModLE.trans_lt (h : x ≲[C] y) (h' : y ≲≲[C] z) : x ≲≲[C] z :=
  fun he => h' (he.trans h)

theorem ModLT.trans (h : x ≲≲[C] y) (h' : y ≲≲[C] z) : x ≲≲[C] z :=
  h.trans_le h'.le

theorem not_modLT : ¬ x ≲≲[C] y ↔ y ≲[C] x :=
  not_not

theorem ModEq.mono (h : x ≈[C] y) (h' : C ≤ D) : x ≈[D] y :=
  ⟨h.1.mono h', h.2.mono h'⟩

theorem ModEq.of_eq (h : Ev (x = y)) : x ≈[C] y :=
  ⟨.of_le (h.mono fun _ hi => hi.le), .of_le (h.mono fun _ hi => hi.ge)⟩

theorem ModEq.refl (x : Fam ℝ) : x ≈[C] x :=
  ⟨.refl _, .refl _⟩

theorem ModEq.symm (h : x ≈[C] y) : y ≈[C] x :=
  ⟨h.2, h.1⟩

theorem ModEq.trans (h : x ≈[C] y) (h' : y ≈[C] z) : x ≈[C] z :=
  ⟨h.1.trans h'.1, h'.2.trans h.2⟩

scoped instance : Trans (ModEq C) (ModEq C) (ModEq C) :=
  ⟨fun h h' => h.trans h'⟩

scoped instance : Trans (ModEq C) (ModLE C) (ModLE C) :=
  ⟨fun h h' => h.1.trans h'⟩

scoped instance : Trans (ModEq C) (ModLT C) (ModLT C) :=
  ⟨fun h h' => h.1.trans_lt h'⟩

scoped instance : Trans (ModLE C) (ModEq C) (ModLE C) :=
  ⟨fun h h' => h.trans h'.1⟩

scoped instance : Trans (ModLE C) (ModLE C) (ModLE C) :=
  ⟨fun h h' => h.trans h'⟩

scoped instance : Trans (ModLE C) (ModLT C) (ModLT C) :=
  ⟨fun h h' => h.trans_lt h'⟩

scoped instance : Trans (ModLT C) (ModEq C) (ModLT C) :=
  ⟨fun h h' => h.trans_le h'.1⟩

scoped instance : Trans (ModLT C) (ModLE C) (ModLT C) :=
  ⟨fun h h' => h.trans_le h'⟩

scoped instance : Trans (ModLT C) (ModLT C) (ModLT C) :=
  ⟨fun h h' => h.trans h'⟩

theorem modEq_sub_zero : x-y ≈[C] 0 ↔ x ≈[C] y := by
  simp only [ModEq, ModLE, sub_zero, zero_sub, neg_sub]

theorem modLE_iff_modEq_of_le (h : Ev (y ≤ x)) : x ≲[C] y ↔ x ≈[C] y :=
  ⟨fun h' => ⟨h', .of_le h⟩, fun h => h.1⟩

theorem modEq_max_zero : max x 0 ≈[C] 0 ↔ C.OK x := by
  rw [← modLE_iff_modEq_of_le (always (le_max_right ..)), modLE_zero]
  constructor
  · exact C.mono (always (le_max_left ..))
  · intro h
    rcases ev_or.mp (always (max_choice x 0)) with h'|h'
    · exact C.mono (h'.mono fun _ hi => hi.le) h
    · exact C.mono (h'.mono fun _ hi => hi.le) (C.const 0)

theorem price_exp : exp x ≪[C] exp y ↔ x ≲[C] y := by
  simp [Price, ModLE]

theorem saving_exp : exp x ≪≪[C] exp y ↔ x ≲≲[C] y :=
  not_congr price_exp

theorem comparable_exp : exp x ≍[C] exp y ↔ x ≈[C] y :=
  and_congr price_exp price_exp

/-! ## Working with the three basic cuts -/

theorem base_ok : base.OK x ↔ ∃ c : ℝ, Ev (x ≤ c) :=
  Iff.rfl

theorem not_base_ok : ¬ base.OK x ↔ Large x := by
  simp only [base_ok, Large, tendsto_atTop, not_exists, ← ev_not, not_le]
  constructor
  · exact fun h c => (h c).mono fun _ hi => hi.le
  · exact fun h c => Large.gt (tendsto_atTop.mpr h) c

theorem little_ok (hs : Large s) :
    (little s).OK x ↔ ∀ ε : ℝ, 0 < ε → Ev (x ≤ ε*s) := by
  simp [little, subpower, hs.exp]

theorem big_ok (hs : Large s) :
    (big s).OK x ↔ ∃ c : ℝ, 0 < c ∧ Ev (x ≤ c*s) := by
  simp [big, power, hs.exp]

theorem little_le_big (s : Fam ℝ) : little s ≤ big s :=
  subpower_le_power _

theorem big_ok_self (s : Fam ℝ) : (big s).OK s := by
  simpa only [log_exp] using power_ok_log (exp s)

theorem Large.not_little (hs : Large s) : ¬(little s).OK s := by
  simpa only [log_exp] using hs.exp.not_ok_log

theorem Large.big_le (hs : Large s) : big s ≤ C ↔ C.OK s := by
  refine ⟨fun h => h _ (big_ok_self s), fun h => hs.exp.power_le ?_⟩
  simpa only [log_exp]

theorem le_little (h : ¬ C.OK s) : C ≤ little s :=
  le_subpower (by simpa only [log_exp])

theorem Large.le_little (hs : Large s) : C ≤ little s ↔ ¬ C.OK s :=
  ⟨fun h he => hs.not_little (h _ he), Ultra.le_little⟩

theorem modLE_base : x ≲[base] y ↔ ∃ c : ℝ, Ev (x ≤ y+c) := by
  simp only [ModLE, base_ok, sub_le_iff_le_add']

theorem modLT_base : x ≲≲[base] y ↔ Large (y-x) :=
  not_base_ok

theorem modLE_little (hs : Large s) :
    x ≲[little s] y ↔ ∀ ε : ℝ, 0 < ε → Ev (x ≤ y + ε*s) := by
  simp only [ModLE, little_ok hs, sub_le_iff_le_add']

theorem modLT_little (hs : Large s) :
    x ≲≲[little s] y ↔ ∃ ε : ℝ, 0 < ε ∧ Ev (x + ε*s < y) := by
  simp [ModLT, modLE_little hs, Ev]

theorem modLE_big (hs : Large s) :
    x ≲[big s] y ↔ ∃ c : ℝ, 0 < c ∧ Ev (x ≤ y + c*s) := by
  simp only [ModLE, big_ok hs, sub_le_iff_le_add']

theorem modLT_big (hs : Large s) :
    x ≲≲[big s] y ↔ ∀ c : ℝ, 0 < c → Ev (x + c*s < y) := by
  simp [ModLT, modLE_big hs, Ev]

theorem modEq_base_zero : x ≈[base] 0 ↔ x ≪[base] 1 := by
  simp only [ModEq, ModLE, base_ok, sub_zero, zero_sub, neg_le,
    price_base, abs_one, mul_one, abs_le, ev_and]
  constructor
  · rintro ⟨⟨a, h⟩, ⟨b, h'⟩⟩
    obtain ⟨c, hc⟩ := exists_gt (max 0 (max a b))
    obtain ⟨hc, ha, hb⟩ := (by simpa using hc : 0 < c ∧ a < c ∧ b < c)
    exact ⟨c, hc, h'.mono fun _ hi => (neg_le_neg hb.le).trans hi,
      h.mono fun _ hi => hi.trans ha.le⟩
  · exact fun ⟨_, _, h, h'⟩ => ⟨⟨_, h'⟩, _, h⟩

theorem modEq_little_zero (hs : Large s) : x ≈[little s] 0 ↔ x ≪≪[base] s := by
  rw [← comparable_exp]
  simpa using subpower_logs (x := exp x) hs.exp

theorem modEq_big_zero (hs : Large s) : x ≈[big s] 0 ↔ x ≪[base] s := by
  rw [← comparable_exp]
  simpa using power_logs (x := exp x) hs.exp

theorem modEq_base : x ≈[base] y ↔ x-y ≪[base] 1 := by
  rw [← modEq_sub_zero, modEq_base_zero]

theorem modEq_little (hs : Large s) : x ≈[little s] y ↔ x-y ≪≪[base] s := by
  rw [← modEq_sub_zero, modEq_little_zero hs]

theorem modEq_big (hs : Large s) : x ≈[big s] y ↔ x-y ≪[base] s := by
  rw [← modEq_sub_zero, modEq_big_zero hs]

theorem base_ok_price : base.OK x ↔ max x 0 ≪[base] 1 := by
  rw [← modEq_max_zero, modEq_base_zero]

theorem little_ok_saving (hs : Large s) : (little s).OK x ↔ max x 0 ≪≪[base] s := by
  rw [← modEq_max_zero, modEq_little_zero hs]

theorem big_ok_price (hs : Large s) : (big s).OK x ↔ max x 0 ≪[base] s := by
  rw [← modEq_max_zero, modEq_big_zero hs]

/-! ## Comparing scales -/

theorem large_exp : Large (exp s) ↔ Large s :=
  ⟨fun h => by simpa only [log_exp] using h.log, Large.exp⟩

theorem gap_exp : Gap (exp s) (exp t) ↔ Split s t :=
  ⟨fun h => ⟨large_exp.mp h.left, large_exp.mp h.right, h.le⟩,
    fun h => ⟨h.left.exp, h.right.exp, h.le⟩⟩

theorem Split.trans {u : Fam ℝ} (h : Split s t) (h' : Split t u) : Split s u :=
  gap_exp.mp ((gap_exp.mpr h).trans (gap_exp.mpr h'))

theorem split_iff (hs : Large s) (ht : Large t) :
    Split s t ↔ s ≪≪[base] t := by
  simp only [← gap_exp, gap_logs hs.exp ht.exp, log_exp]

theorem Split.saving (h : Split s t) : s ≪≪[base] t :=
  (split_iff h.left h.right).mp h

theorem Gap.split_log (h : Gap s t) : Split (log s) (log t) :=
  (split_iff h.left.log h.right.log).mpr ((gap_logs h.left h.right).mp h)

theorem Gap.split (h : Gap s t) : Split s t :=
  (split_iff h.left h.right).mpr (by price [h])

theorem Large.split_log (hs : Large s) : Split (Real.log s) s :=
  hs.gap_log.split

theorem Large.split_exp (hs : Large s) : Split s (Real.exp s) :=
  hs.gap_exp.split

theorem Large.power_le_little (hs : Large s) : power s ≤ little s :=
  hs.gap_exp.le

theorem big_le_big (hs : Large s) (ht : Large t) :
    big s ≤ big t ↔ s ≪[base] t := by
  rw [hs.big_le, ← modLE_zero, modLE_iff_modEq_of_le (hs.ge 0), modEq_big_zero ht]

theorem little_le_little (hs : Large s) (ht : Large t) :
    little s ≤ little t ↔ s ≪[base] t := by
  rw [ht.le_little, ← modLE_zero, modLE_iff_modEq_of_le (ht.ge 0), modEq_little_zero hs, not_saving]

theorem big_le_little (hs : Large s) (ht : Large t) :
    big s ≤ little t ↔ s ≪≪[base] t := by
  rw [hs.big_le, ← modLE_zero, modLE_iff_modEq_of_le (hs.ge 0), modEq_little_zero ht]

theorem little_le_big_of_price (hs : Large s) (ht : Large t) (h : s ≪[base] t) :
    little s ≤ big t :=
  (little_le_big _).trans ((big_le_big hs ht).mpr h)

theorem little_le_big_iff (hs : Large s) (ht : Large t) :
    little s ≤ big t ↔ s ≪[base] t := by
  refine ⟨fun h => ?_, little_le_big_of_price hs ht⟩
  by_contra hn
  have hm : √(s*t) ≈[little s] 0 := (modEq_little_zero hs).mpr (by price [hs, ht, hn])
  have := (modEq_big_zero ht).mp (hm.mono h)
  price [this, hn, hs, ht]

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra
