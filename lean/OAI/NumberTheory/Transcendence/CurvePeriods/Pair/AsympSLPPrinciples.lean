module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPProxy

/-!
# Principles relating sizes, cuts and logs

These principles support an LP-based inference engine for asymptotic estimates.
In addition to LP and elementary rules (for sums, products, powers etc.), we can
use more expensive two-way reasoning about scales. For example, with `C = little s`
(a cut allowing additive losses o(s)), an additive estimate `x ≲[C] 0` and
nonnegativity together imply a multiplicative estimate `x ≪≪[base] s`.

We give some general principles, then rules specific to various operations.

General principles:

* Two-way reasoning via monotonicity of log.
* A cut may be anchored at a scale, corresponding to big-O or little-o
  of the scale. At a cut with such an anchor we can convert a `Cut.OK` statement
  on a quantity into a log comparison and vice versa.
* Exploiting extremality of the anchored cuts gives rules inferring
  inequalities between cuts.

The use of anchors is a fairly expensive feature; ordinarily we can use the
basic bound on the anchor itself and the fact that log growth is slow. More
rules can be activated if needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

open Filter Real

/-! ## Pairwise log comparisons

As well as using monotonicity on positive terms, we can reason about magnitudes
even when signs are not yet fixed. Magnitude reasoning has a cost, so it's
useful also to have rules that don't need the absolute value. -/

open PriceProof (NN NZ)

section
variable (x y : Fam ℝ)

private theorem posEvent (hx : NN x) (hn : NZ x) : Ev (0 < x) :=
  (hx.and hn).mono fun _ hi => hi.1.lt_of_ne hi.2.symm

private theorem absEvent (hn : NZ x) : Ev (0 < |x|) :=
  hn.mono fun _ hi => abs_pos.mpr hi

/-- Forward inferences for quantities x,y involved in an eventual comparison. -/
theorem leLink :
    (ELe x y → NN x → NN y ∧ (NZ x → NZ y ∧ ELe (log x) (log y))) ∧
    (¬ ELe x y →
      ELe y x ∧
      (NN y → NN x ∧ NZ x ∧ (NZ y → ¬ ELe (log x) (log y)))) := by
  constructor
  · intro h hx
    obtain ⟨hy, p⟩ := PriceProof.leRule _ _ h hx
    exact ⟨hy, fun hn => ⟨p.ne hn,
      ((posEvent _ hx hn).and h).mono fun _ hi => log_le_log hi.1 hi.2⟩⟩
  · intro hn
    have h := PriceProof.notLeRule _ _ hn
    refine ⟨h.mono fun _ hi => hi.le, fun hy => ?_⟩
    obtain ⟨⟨hx,_⟩, hx'⟩ := PriceProof.ltRule _ _ h hy
    refine ⟨hx, hx', fun hny => ev_not.mp ?_⟩
    exact ((posEvent _ hy hny).and h).mono fun _ hi => (log_lt_log hi.1 hi.2).not_ge

theorem eqLink :
    Ev (x = y) →
      (NN x ↔ NN y) ∧ (NZ x ↔ NZ y) ∧ Ev (log x = log y) := by
  intro h
  obtain ⟨a,b,c,d,_⟩ := PriceProof.eqRule _ _ h
  exact ⟨⟨a,b⟩, ⟨c,d⟩, h.mono fun _ hi => congrArg _ hi⟩

theorem magLink :
    NZ x → NZ y →
      (ELe (log x) (log y) ↔ ELe |x| |y|) ∧
      (¬ base.OK (log x - log y) → ¬ ELe |x| (margin * |y|)) := by
  intro hx hy
  constructor
  · apply eventually_congr
    filter_upwards [absEvent _ hx, absEvent _ hy] with i hi hj
    rw [← log_abs x, ← log_abs y, log_le_log_iff hi hj]
  · intro h he
    have p := price_base.mpr ⟨margin, marginPos, he⟩
    exact h (p hx).2

end

/-! ## Large quantities -/

theorem largeIff (x : Fam ℝ) : Large x ↔ ¬ base.OK x :=
  not_base_ok.symm

theorem largeLink (x : Fam ℝ) :
    (Large x → NN x ∧ NZ x ∧ ¬ base.OK (log x)) ∧
    (¬Large x → NN x → base.OK (log x)) := by
  constructor
  · intro h
    obtain ⟨hx, hx', _⟩ := PriceProof.largeRule _ h
    exact ⟨hx, hx', not_base_ok.mpr h.log⟩
  · intro h hx
    have hb := not_not.mp (mt not_base_ok.mp h)
    refine base.mono ?_ hb
    filter_upwards [hx] with i hi
    rcases hi.eq_or_lt with he|he
    · simp [← he]
    · linarith [log_le_sub_one_of_pos he]

/-! ## Anchors -/

/-- If `P`, scale is growing and C is the little-o cut. If not `P`, C is degenerate. -/
structure Small (C : Cut) (s : Fam ℝ) (P : Prop) : Prop where
  on : P → Large s ∧ C = little s
  off : ¬P → ∀ x : Fam ℝ, C.OK x

/-- If `P`, scale is growing and C is the big-O cut. If not `P`, C is degenerate. -/
structure Big (C : Cut) (s : Fam ℝ) (P : Prop) : Prop where
  on : P → Large s ∧ C = big s
  off : ¬P → ∀ x : Fam ℝ, C.OK x

section
variable (s : Fam ℝ)

private theorem cutExt {C D : Cut} (h : ∀ x : Fam ℝ, C.OK x ↔ D.OK x) : C = D := by
  have he : C.OK = D.OK := funext fun x => propext (h x)
  cases C; cases D
  congr

theorem littleAnchor : Small (little s) s (Large s) :=
  ⟨fun h => ⟨h, rfl⟩, fun hn _ h => (hn (large_exp.mp h)).elim⟩

theorem bigAnchor : Big (big s) s (Large s) :=
  ⟨fun h => ⟨h, rfl⟩, fun hn _ h => (hn (large_exp.mp h)).elim⟩

theorem subpowerAnchor : Small (subpower s) (log s) (Large s) := by
  refine ⟨fun h => ⟨h.log, cutExt fun x => ?_⟩, fun hn _ h => (hn h).elim⟩
  rw [little_ok h.log]
  exact ⟨fun hx => hx h, fun hx _ => hx⟩

theorem powerAnchor : Big (power s) (log s) (Large s) := by
  refine ⟨fun h => ⟨h.log, cutExt fun x => ?_⟩, fun hn _ h => (hn h).elim⟩
  rw [big_ok h.log]
  exact ⟨fun hx => hx h, fun hx _ => hx⟩

end

section
variable (C : Cut) (s : Fam ℝ) (P : Prop)

private theorem slowLog {s : Fam ℝ} (h : Large s) : (little s).OK (log s) :=
  h.power_le_little _ (power_ok_log s)

/-- Basic activations, including slowness of log. -/
theorem smallBasic (h : Small C s P) :
    P → Large s ∧ (¬ C.OK s) ∧ C.OK (log s) ∧ (¬ C ≤ base) := by
  intro hp
  obtain ⟨hs, rfl⟩ := h.on hp
  exact ⟨hs, hs.not_little, slowLog hs, fun he =>
    not_base_ok.mpr hs.log (he _ (slowLog hs))⟩

theorem bigBasic (h : Big C s P) :
    C.OK s ∧ (P → Large s ∧ C.OK (log s)) := by
  by_cases hp : P
  · obtain ⟨hs, rfl⟩ := h.on hp
    exact ⟨big_ok_self s, fun _ => ⟨hs, little_le_big s _ (slowLog hs)⟩⟩
  · exact ⟨h.off hp s, fun he => (hp he).elim⟩

/-- Order characterizations. -/
theorem smallEdge (h : Small C s P) (D : Cut) :
    D ≤ C ↔ (P → ¬ D.OK s) := by
  by_cases hp : P
  · obtain ⟨hs, rfl⟩ := h.on hp
    simp [hs.le_little, hp]
  · exact iff_of_true (fun x _ => h.off hp x) (fun he => (hp he).elim)

theorem bigEdge (h : Big C s P) (D : Cut) :
    (P → (C ≤ D ↔ D.OK s)) ∧ (¬ P → D ≤ C) := by
  refine ⟨fun hp => ?_, fun hp x _ => h.off hp x⟩
  obtain ⟨hs, rfl⟩ := h.on hp
  exact hs.big_le

theorem mixedEdge (h : Small C s P) (D : Cut) (t : Fam ℝ) (Q : Prop) (h' : Big D t Q) :
    P → Q → (C ≤ D ↔ D.OK s) := by
  intro hp hq
  obtain ⟨hs, rfl⟩ := h.on hp
  obtain ⟨ht, rfl⟩ := h'.on hq
  rw [little_le_big_iff hs ht, ← big_le_big hs ht, hs.big_le]

/-- Two-way bridge: for a positive magnitude the `OK` classification corresponds to a
log inequality relative to the anchor's log. Expressed with a guarded equivalence that
even handles inactive cut and vanishing quantity. -/
theorem smallBridge (h : Small C s P) (x : Fam ℝ) :
    C.OK |x| ↔ (P → NZ x → ¬ base.OK (log s - log x)) := by
  by_cases hp : P
  · obtain ⟨hs, rfl⟩ := h.on hp
    have hn : Ev (s ≠ 0) := (largeLink _).1 hs |>.2.1
    simp only [little_ok_saving hs, max_eq_left (abs_nonneg (_ : ℝ)), Saving, Price, hn,
      hp, true_implies, not_and, abs_ne_zero, log_abs]
  exact iff_of_true (h.off hp _) (fun he => (hp he).elim)

theorem bigBridge (h : Big C s P) (x : Fam ℝ) :
    C.OK |x| ↔ (P → NZ x → base.OK (log x - log s)) := by
  by_cases hp : P
  · obtain ⟨hs, rfl⟩ := h.on hp
    have hn : Ev (s ≠ 0) := (largeLink _).1 hs |>.2.1
    simp only [big_ok_price hs, max_eq_left (abs_nonneg (_ : ℝ)), Price, hn, hp,
      true_and, true_implies, abs_ne_zero, log_abs]
  exact iff_of_true (h.off hp _) (fun he => (hp he).elim)

end

theorem baseBridge (x : Fam ℝ) :
    base.OK |x| ↔ base.OK (log x) := by
  rw [base_ok_price]
  simp only [max_eq_left (abs_nonneg (_ : ℝ)), price_abs_left]
  have h : Ev ((1:ℝ) ≠ 0) := always one_ne_zero
  simp only [Price, h, log_one, sub_zero, true_and]
  constructor
  · intro hf
    by_cases h : Ev (x ≠ 0)
    · exact hf h
    exact Cut.congr ((ev_not.mpr h).mono fun _ hi => by rw [not_not.mp hi, log_zero]) (base.const 0)
  · exact fun hx _ => hx

/-! ## Rules by operation

Use NZ for a non-vanishing magnitude; this is crucial for inferring log
inequalities sensibly. Besides multiplicative estimates we aim to help LP
capture elementary arithmetic and sign facts. -/

theorem zeroFacts :
    NN 0 ∧ ¬ NZ 0 ∧ Ev (log 0 = 0) :=
  ⟨PriceProof.zeroRule.1, PriceProof.zeroRule.2, always log_zero⟩

theorem oneFacts :
    NN 1 ∧ NZ 1 ∧ ¬ NN (-1) ∧ Ev (log 1 = 0) ∧ base.OK 1 :=
  ⟨PriceProof.oneRule.1, PriceProof.oneRule.2,
    ev_not.mp (always (by norm_num)), always log_one, base.const 1⟩

theorem staticFacts (x : ℝ) :
    base.OK x ∧ base.OK (-x) ∧ base.OK (log x) ∧ base.OK (-log x) :=
  ⟨base.const _, base.const _, base.const _, base.const _⟩

theorem zeroLog (x : Fam ℝ) :
    ¬ NZ x → Ev (log x = 0) :=
  fun h => (ev_not.mpr h).mono fun _ hi => (congrArg log (not_not.mp hi)).trans log_zero

section
variable (x : Fam ℝ)

theorem negFacts :
    (NZ x ↔ NZ (-x)) ∧ Ev (log (-x) = log x) :=
  ⟨(by simp [PriceProof.NZ]), always (log_neg_eq_log _)⟩

theorem expFacts :
    NN (exp x) ∧ NZ (exp x) ∧ Ev (log (exp x) = x) :=
  ⟨(PriceProof.expRule _).1, (PriceProof.expRule _).2, always (log_exp _)⟩

theorem magFacts :
    NN |x| ∧ (NZ x ↔ ¬ ELe |x| 0) ∧
    ELe x |x| ∧ ELe (-x) |x| ∧
    (NN x → ELe |x| x) ∧
    (¬ NN x → ELe |x| (-x)) :=
  ⟨always (abs_nonneg _),
    (by simp [PriceProof.NZ, ELe]),
    always (le_abs_self _), always (neg_le_abs _),
    fun h => h.mono fun _ hi => (abs_of_nonneg hi).le,
    fun h => (ev_not.mpr h).mono fun _ hi => (abs_of_neg (not_le.mp hi)).le⟩

theorem absFacts :
    (NZ x ↔ NZ |x|) ∧ Ev (log |x| = log x) :=
  ⟨(by simp [PriceProof.NZ]), always (log_abs _)⟩

theorem sqrtFacts :
    NN √x ∧ (NZ √x ↔ NN x ∧ NZ x) ∧
      (NN x → Ev (2*log √x = log x)) := by
  obtain ⟨a,b,c,_⟩ := PriceProof.sqrtRule x
  refine ⟨a, ⟨c, fun ⟨h,h'⟩ => b h h'⟩, fun h => ?_⟩
  filter_upwards [h] with i hi
  rw [log_sqrt hi]; ring

theorem invFacts :
    (NN x ↔ NN x⁻¹) ∧ (NZ x ↔ NZ x⁻¹) ∧ Ev (log x⁻¹ = -log x) := by
  simp [PriceProof.NN, PriceProof.NZ]

theorem powFacts (n : Fam ℕ) :
    (NN x → NN (x^n)) ∧
    (NZ (x^n) ↔ NZ ↑n → NZ x) ∧
    Ev (log (x^n) = n * log x) := by
  obtain ⟨a,b,c,_⟩ := PriceProof.powRule x n
  refine ⟨a, ⟨Function.swap c, ?_⟩, always (log_pow ..)⟩
  intro h
  by_cases hn : NZ ↑n
  · exact b (h hn)
  filter_upwards [ev_not.mpr hn] with i hi
  have he : n = 0 := Nat.cast_eq_zero.mp (not_not.mp hi)
  simp [he]

end

section
variable (x y : Fam ℝ)

theorem evIff (p q : Fam Prop) : Ev (p ↔ q) ↔ (Ev p ↔ Ev q) := by
  simp only [iff_iff_implies_and_implies, ev_and, ev_imp]

theorem mulFacts :
    (NN x → NN y → NN (x*y)) ∧
    (NZ (x*y) ↔ NZ x ∧ NZ y) ∧
    (NZ (x*y) →
      ((NN x ↔ NN y) ↔ NN (x*y)) ∧
      Ev (log (x*y) = log x + log y)) := by
  have nz : NZ (x*y) ↔ NZ x ∧ NZ y := ev_mul_ne_zero
  refine ⟨(PriceProof.mulRule _ _).1, nz, fun h => ?_⟩
  obtain ⟨hx,hy⟩ := nz.mp h
  refine ⟨?_, (hx.and hy).mono fun _ hi => log_mul hi.1 hi.2⟩
  unfold PriceProof.NN
  rw [← evIff]
  apply eventually_congr
  filter_upwards [hx, hy] with i hx hy
  dsimp at *
  rw [mul_nonneg_iff]
  grind

theorem rpowFacts :
    (NZ y → NZ (x^y) → NZ x) ∧
    (¬ NZ y → Ev (x^y = 1)) ∧
      (NN x → NN (x^y) ∧ (NZ x → NZ (x^y)) ∧ Ev (log (x^y) = y * log x)) := by
  obtain ⟨a,b⟩ := PriceProof.rpowRule x y
  refine ⟨a, ?_, fun h => ⟨(b h).1, (b h).2.1, ?_⟩⟩
  · intro h
    filter_upwards [ev_not.mpr h] with i hi
    have he : y = 0 := not_not.mp hi
    simp [he]
  · filter_upwards [h] with i hi
    by_cases hx : x = 0
    · by_cases hy : y = 0
      · simp [hy]
      · simp [hx, zero_rpow hy]
    · exact log_rpow (hi.lt_of_ne (Ne.symm hx)) _

end

/-! ## Casts and rounding -/

section
variable (x : Fam ℝ)

theorem floorFacts :
    Ev (↑⌊x⌋ ≤ x) ∧ Ev (x < ↑⌊x⌋ + 1) :=
  ⟨always (Int.floor_le _), always (Int.lt_floor_add_one _)⟩

theorem ceilFacts :
    Ev (x ≤ ↑⌈x⌉) ∧ Ev (↑⌈x⌉ < x + 1) :=
  ⟨always (Int.le_ceil _), always (Int.ceil_lt_add_one _)⟩

theorem floorNatFacts :
    Ev (↑⌊x⌋₊ ≤ max x 0) ∧ Ev (x < ↑⌊x⌋₊ + 1) := by
  refine ⟨always ?_, always (Nat.lt_floor_add_one _)⟩
  intro
  rcases le_total 0 x with h|h
  · exact le_max_of_le_left (Nat.floor_le h)
  simp [Nat.floor_of_nonpos h]

theorem ceilNatFacts :
    Ev (x ≤ ↑⌈x⌉₊) ∧ Ev (↑⌈x⌉₊ < max x 0 + 1) := by
  refine ⟨always (Nat.le_ceil _), always ?_⟩
  intro
  exact (Nat.cast_le.mpr (Nat.ceil_mono (le_max_left ..))).trans_lt
    (Nat.ceil_lt_add_one (le_max_right ..))

end

section
variable (x y : Fam ℕ) (n : Fam ℕ)

theorem natLe : Ev (x ≤ y) ↔ Ev ((x : ℝ) ≤ y) :=
  eventually_congr (always Nat.cast_le.symm)

theorem natLt : Ev (x < y) ↔ Ev ((x : ℝ) < y) :=
  eventually_congr (always Nat.cast_lt.symm)

theorem natEq : Ev (x = y) ↔ Ev ((x : ℝ) = y) :=
  eventually_congr (always Nat.cast_inj.symm)

theorem natNe : Ev (x ≠ y) ↔ Ev ((x : ℝ) ≠ y) :=
  eventually_congr (always Nat.cast_inj.not.symm)

theorem natAdd : Ev ((↑(x + y : ℕ) : ℝ) = (x:ℝ) + y) :=
  always (Nat.cast_add ..)

theorem natMul : Ev ((↑(x * y : ℕ) : ℝ) = (x:ℝ) * y) :=
  always (Nat.cast_mul ..)

theorem natPow : Ev ((↑(x ^ n : ℕ) : ℝ) = (x:ℝ) ^ n) :=
  always (Nat.cast_pow ..)

theorem natMax : Ev ((↑(max x y : ℕ) : ℝ) = max (x:ℝ) y) :=
  always (Nat.cast_max ..)

theorem natMin : Ev ((↑(min x y : ℕ) : ℝ) = min (x:ℝ) y) :=
  always (Nat.cast_min ..)

end

section
variable (x y : Fam ℤ) (n : Fam ℕ)

theorem intLe : Ev (x ≤ y) ↔ Ev ((x : ℝ) ≤ y) :=
  eventually_congr (always Int.cast_le.symm)

theorem intLt : Ev (x < y) ↔ Ev ((x : ℝ) < y) :=
  eventually_congr (always Int.cast_lt.symm)

theorem intEq : Ev (x = y) ↔ Ev ((x : ℝ) = y) :=
  eventually_congr (always Int.cast_inj.symm)

theorem intNe : Ev (x ≠ y) ↔ Ev ((x : ℝ) ≠ y) :=
  eventually_congr (always Int.cast_inj.not.symm)

theorem intAdd : Ev ((↑(x + y : ℤ) : ℝ) = (x:ℝ) + y) :=
  always (Int.cast_add ..)

theorem intMul : Ev ((↑(x * y : ℤ) : ℝ) = (x:ℝ) * y) :=
  always (Int.cast_mul ..)

theorem intPow : Ev ((↑(x ^ n : ℤ) : ℝ) = (x:ℝ) ^ n) :=
  always (Int.cast_pow ..)

theorem intMax : Ev ((↑(max x y : ℤ) : ℝ) = max (x:ℝ) y) :=
  always (Int.cast_max ..)

theorem intMin : Ev ((↑(min x y : ℤ) : ℝ) = min (x:ℝ) y) :=
  always (Int.cast_min ..)

theorem intNeg : Ev ((↑(-x : ℤ) : ℝ) = -(x:ℝ)) :=
  always (Int.cast_neg ..)

theorem intSub : Ev ((↑(x - y : ℤ) : ℝ) = (x:ℝ) - y) :=
  always (Int.cast_sub ..)

theorem intAbs : Ev ((↑(|x| : ℤ) : ℝ) = |(x:ℝ)|) :=
  always (Int.cast_abs ..)

end

theorem natSub (x y : Fam ℕ) :
    Ev ((↑(x-y : ℕ) : ℝ) = max ((x:ℝ) - y) 0) :=
  always (by
    intro
    rcases le_total y x with h|h
    · rw [Nat.cast_sub h, max_eq_left (sub_nonneg.mpr (Nat.cast_le.mpr h))]
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero,
        max_eq_right (sub_nonpos.mpr (Nat.cast_le.mpr h))])

theorem natSucc (x : Fam ℕ) :
    Ev ((x.succ : ℝ) = x + 1) :=
  always (Nat.cast_succ _)

theorem natFacts (x : Fam ℕ) :
    NN ↑x ∧ (NZ ↑x → ELe 1 ↑x) :=
  ⟨PriceProof.castRule _, fun h =>
    h.mono fun _ hi => Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr (Nat.cast_ne_zero.mp hi))⟩

theorem intFacts (x : Fam ℤ) :
    NZ ↑x → ELe 1 ↑x ∨ ELe ↑x (-1) := by
  intro h
  apply ev_or.mp
  filter_upwards [h] with i hi
  have hx : x ≠ 0 := Int.cast_ne_zero.mp hi
  exact_mod_cast (show 1 ≤ x ∨ x ≤ -1 by omega)

theorem intCastNat (x : Fam ℕ) :
    Ev (((x:ℤ):ℝ) = x) :=
  always (Int.cast_natCast _)

theorem natAbsInt (x : Fam ℤ) :
    Ev ((x.natAbs : ℝ) = |(x:ℝ)|) :=
  always (by simp)

theorem natToNat (x : Fam ℤ) :
    Ev ((x.toNat : ℝ) = max (x:ℝ) 0) :=
  always (by intro; exact_mod_cast Int.ofNat_toNat x)

/-! ## Clausification helpers -/

theorem neSplit (x y : Fam ℝ) :
    ENe x y ↔ ¬ ELe x y ∨ ¬ ELe y x := by
  simp only [ENe, ELe, ← ev_not, ← ev_or]
  exact eventually_congr (always (by intro; simp only [not_le]; grind))

theorem evLT (x y : Fam ℝ) : Ev (x < y) ↔ ¬ ELe y x := by
  simp only [ELe, ← ev_not, not_le]

theorem evEQ (x y : Fam ℝ) : Ev (x = y) ↔ ¬ ENe x y := by
  simp only [ENe, ← ev_not, not_ne_iff]

theorem liftEvent (p : Prop) : p ↔ Ev p :=
  (ev_const p).symm

theorem priceIff (c : Cut) (x y : Fam ℝ) :
    x ≪[c] y ↔ (NZ x → NZ y ∧ c.OK (log x - log y)) :=
  Iff.rfl

theorem savingIff (c : Cut) (x y : Fam ℝ) :
    x ≪≪[c] y ↔ ¬ y ≪[c] x :=
  Iff.rfl

theorem comparableIff (c : Cut) (x y : Fam ℝ) :
    x ≍[c] y ↔ x ≪[c] y ∧ y ≪[c] x :=
  Iff.rfl

theorem modLeIff (c : Cut) (x y : Fam ℝ) :
    x ≲[c] y ↔ c.OK (x-y) :=
  Iff.rfl

theorem modLtIff (c : Cut) (x y : Fam ℝ) :
    x ≲≲[c] y ↔ ¬ y ≲[c] x :=
  Iff.rfl

theorem modEqIff (c : Cut) (x y : Fam ℝ) :
    x ≈[c] y ↔ x ≲[c] y ∧ y ≲[c] x :=
  Iff.rfl

theorem gapIff (x y : Fam ℝ) :
    Gap x y ↔ Large x ∧ Large y ∧ power x ≤ subpower y :=
  ⟨PriceProof.gapRule _ _, fun ⟨h,h',h''⟩ => ⟨h,h',h''⟩⟩

theorem splitIff (x y : Fam ℝ) :
    Split x y ↔ Large x ∧ Large y ∧ big x ≤ little y :=
  ⟨fun h => ⟨h.left,h.right,h.le⟩, fun ⟨h,h',h''⟩ => ⟨h,h',h''⟩⟩

theorem splitLink (x y : Fam ℝ) :
    Large x → Large y → (big x ≤ little y ↔ x ≪≪[base] y) :=
  fun h h' => big_le_little h h'

theorem cutLt (c d : Cut) : c < d ↔ c ≤ d ∧ ¬ d ≤ c :=
  Iff.rfl

theorem cutEq (c d : Cut) : c = d ↔ c ≤ d ∧ d ≤ c :=
  ⟨fun h => ⟨h.le,h.ge⟩, fun ⟨h,h'⟩ => cutExt fun _ => ⟨h _, h' _⟩⟩

end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP
