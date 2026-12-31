module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel.Rates

/-!
# Common collisions along the rational integer line

For each window of consecutive j's we can use a single positive rational
integer input difference producing collisions; the globally small choice
and the globally large choice.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel

open ArithmeticGeometry.Langlands

open Polynomial _root_.NumberField Module Filter Topology

section

variable {Y : Type} [Finite Y] {A T : ℝ} (f : {n : ℕ // (n : ℝ) ≤ A} → Y)
  (h : (Nat.card Y : ℝ) ≤ T)

include h in
private lemma collide {d : ℕ} (hA : T * d ≤ A) :
    ∃ x y, f x = f y ∧ x.val + d ≤ y.val ∧ (y.val : ℝ) ≤ T * d := by
  have le (i : Fin (Nat.card Y + 1)) : ((i.val * d : ℕ) : ℝ) ≤ T * d := by
    rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (((Nat.cast_le (α := ℝ)).mpr
      (Nat.le_of_lt_succ i.isLt)).trans h) (by positivity)
  let z (i : Fin (Nat.card Y + 1)) := f ⟨i.val * d, (le i).trans hA⟩
  have n : ¬ Function.Injective z := fun g => by
    simpa using Nat.card_le_card_of_injective _ g
  rw [Function.not_injective_iff] at n
  obtain ⟨i, j, eq, lt⟩ : ∃ i j, z i = z j ∧ i < j := by
    obtain ⟨i, j, e, ne⟩ := n
    rcases lt_or_gt_of_ne ne with l|g
    · exact ⟨_, _, e, l⟩
    · exact ⟨_, _, e.symm, g⟩
  refine ⟨_, _, eq, ?_, le _⟩
  simpa [Nat.succ_mul] using Nat.mul_le_mul_right d (show i.val + 1 ≤ j.val from lt)

end

/-- Top remainder coefficient. -/
def top {L : Type} [CommRing L] (P : L[X]) (j : ℕ) :=
  (X ^ j %ₘ P).coeff (P.natDegree - 1)

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {R : ℝ}
  {P : (integers K)[X]} {p : Schedule c R}

section
variable (p P)
variable (r : Digits c)

/-- Correction variety. -/
private def cor (j : ℕ) := {z : 𝓞 E | c.red (p.b (v p j)) z = 0 ∧
  house (z : E) ≤ (r.C + 1) * B p j}

private def cost := (2 * (r.C + 1) + 1) ^ finrank ℚ E

private lemma card_cor (j) :
    (cor p r j).Finite ∧ (Nat.card (cor p r j) : ℝ) ≤ cost r := by
  rw [Nat.card_coe_set_eq]
  exact c.packing (add_pos r.pos one_pos).le 0 (fun _ h => h)

private lemma rep_house {n} (w : Word K n) : house (r.rep w : E) ≤ r.C * c.base ^ n :=
  (pi_norm_le_iff_of_nonneg (mul_nonneg r.pos.le (pow_nonneg c.base_pos.le n))).mpr (r.short w)

/-- Alphabet: correction and high tail. -/
private abbrev Letter (j) := (cor p r j) × Set.range (p.oneAt r P (v p j))

private def line (j) (x : ℕ) (hx : (x : ℝ) ≤ B p j) : Letter P p r j :=
  let w : Word K (p.b (v p j)) := x
  (⟨r.rep w - x, by
    constructor
    · simp [r.sectionRep, w]
    · push_cast
      have e : house (x : E) = (x : ℝ) := by
        simpa using house_intCast (K := E) x
      rw [add_mul, one_mul]
      exact (House.house_sub_le ..).trans (add_le_add (rep_house r w) (e.trans_le hx))⟩,
   ⟨p.oneAt r P _ w, _, rfl⟩)

/-- A bounded numerator lifting u times the top coefficient. -/
structure Spot (j u : ℕ) (a : 𝓞 E) : Prop where
  pos : 0 < u
  small : (u : ℝ) ≤ B p j
  low : house (a : E) ≤ D p r j
  red : c.red (v p j) a = u * Word.mk (v p j) (top P j)

private lemma spot {j x y} {hx hy} (hs : p.speed ≤ 1)
    (e : line P p r j x hx = line P p r j y hy) (l : x < y) :
    ∃ a, Spot P p r j (y-x) a := by
  let g (x : ℕ) := r.rep (x : Word K (p.b (v p j)))
  let f (x : ℕ) := top P j * c.int (g x)
  let z (x : ℕ) := r.rep (Word.mk (p.d (v p j)) (f x))
  have a : g x - x = g y - y := congrArg (fun a => a.1.val) e
  have b : p.oneAt r P (v p j) x = p.oneAt r P (v p j) y :=
    congrArg (fun a => a.2.val) e
  rw [Schedule.oneAt, Schedule.oneAt, j_v p hs] at b
  refine ⟨z y - z x, Nat.sub_pos_of_lt l,
    le_trans (by exact_mod_cast Nat.sub_le y x) hy, ?_, ?_⟩
  · refine le_trans ?_ (bound p r hs j)
    rw [two_mul]
    push_cast
    exact (House.house_sub_le ..).trans (add_le_add (rep_house r _) (rep_house r _))
  · change Word.mk _ (f x) - c.red _ (z x) = Word.mk _ (f y) - c.red _ (z y) at b
    have a' : g y - g x = y - x := by linear_combination -a
    have b' : c.red (v p j) (z y) - c.red (v p j) (z x) =
        Word.mk _ (f y) - Word.mk _ (f x) := by linear_combination b
    rw [map_sub, b', ← map_sub]
    unfold f
    rw [← mul_sub, ← map_sub, a', mul_comm]
    simp [Nat.cast_sub l.le]

private abbrev width := 2 * P.natDegree

private def price (j) := ∏ i : Fin (width P + 1),
  cost r * p.single r P (v p (j+i))

private lemma price_rate (h : Rate (fun n => p.single r P n) 0) :
    Rate (price P p r) 0 := by
  refine Rate.prod_zero _ (fun i => ?_) _
  have he := h.comp (v_top p) (v_lim p)
  rw [zero_mul] at he
  have := r.pos
  exact (he.add i.val).const_mul (by unfold cost; positivity)

/-- Simultaneous numerators with one denominator. -/
def Window (j u : ℕ) := ∀ i, i ≤ 2 * P.natDegree → ∃ a, Spot P p r (j+i) u a

private lemma sample (hs : p.speed ≤ 1) {j d : ℕ} (hd : 0 < d)
    (h : price P p r j * d ≤ B p j) :
    ∃ u, d ≤ u ∧ (u : ℝ) ≤ price P p r j * d ∧ Window P p r j u := by
  have : ∀ j, Finite (cor p r j) := fun j => (card_cor p r j).1
  let Y := (i : Fin (width P + 1)) → Letter P p r (j+i)
  let map (z : {n : ℕ // (n : ℝ) ≤ B p j}) : Y := fun i =>
    line P p r _ z (z.property.trans (B_mono p (Nat.le_add_right ..)))
  have card : (Nat.card Y : ℝ) ≤ price P p r j := by
    rw [Nat.card_pi, Nat.cast_prod]
    refine Finset.prod_le_prod₀ (by intros; positivity) fun i _ => ?_
    rw [Nat.card_prod, Nat.cast_mul, Nat.card_coe_set_eq (Set.range _)]
    exact mul_le_mul_of_nonneg_right (card_cor p r _).2 (by positivity)
  obtain ⟨x, y, e, l, b⟩ := collide map card h
  refine ⟨y.val - x.val, by omega, le_trans (by exact_mod_cast Nat.sub_le _ _) b,
    fun i hi => ?_⟩
  exact spot P p r hs (congrFun e ⟨i, Nat.lt_succ_of_le hi⟩) (by omega)

lemma samples (hs : p.speed ≤ 1) (h : Rate (fun n => p.single r P n) 0) :
    ∃ T, Rate T 0 ∧ ∀ᶠ j in atTop,
      (∃ u, Window P p r j u ∧ (u : ℝ) ≤ T j) ∧
      (∃ u, Window P p r j u ∧ B p j ≤ 2 * T j * u) := by
  have rate := price_rate P p r h
  refine ⟨_, rate, ?_⟩
  filter_upwards [rate.pos, rate.lt (B_rate p) (bRate_pos p)] with j hp b
  constructor
  · obtain ⟨u, _, a, w⟩ := sample P p r hs (j := j) Nat.one_pos (by simpa using b.le)
    exact ⟨_, w, by simpa using a⟩
  · have t := (one_le_div hp).mpr b.le
    let d := ⌊B p j / price P p r j⌋₊
    have hd : 0 < d := Nat.floor_pos.mpr t
    obtain ⟨u, l, _, w⟩ := sample P p r hs (j := j) hd
      ((le_div_iff₀' hp).mp (Nat.floor_le (by linarith)))
    refine ⟨_, w, ?_⟩
    rw [mul_comm 2, mul_assoc, ← div_le_iff₀' hp]
    refine (Nat.lt_floor_add_one _).le.trans ?_
    change (d : ℝ) + 1 ≤ _
    exact_mod_cast (show d + 1 ≤ 2 * u by omega)
end

variable (K) in
lemma nat_lower (n : ℕ) : (n : ℝ)⁻¹ ≤ ‖(n : K)‖ := by
  induction n using Nat.recOnMul with
  | zero => simp
  | one => simp
  | prime n h =>
    rcases lt_or_ge ‖(n : K)‖ 1 with h'|h'
    · have e := congrArg Subtype.val ((resChar_eq_iff K ⟨n, h⟩).mpr h')
      rw [show n = (resChar K).val from e.symm, norm_resChar]
    · exact (inv_le_one_of_one_le₀ (by exact_mod_cast h.one_lt.le)).trans h'
  | mul a b ha hb =>
    rw [Nat.cast_mul, Nat.cast_mul, norm_mul, mul_inv]
    exact mul_le_mul ha hb (by positivity) (by positivity)

variable {r : Digits c}

lemma Spot.prec {j u a} (h : Spot P p r j u a)
    {z : E} (hz : (a : E) = u * z) :
    ‖(top P j).val - c.emb z‖ ≤ u * (q K ^ v p j)⁻¹ := by
  have red : Word.mk (v p j) ((u : integers K) * top P j - c.int a) = 0 := by
    rw [map_sub, map_mul, map_natCast, ← c.red_apply, h.red, sub_self]
  have b := Word.mk_eq_zero.mp red
  push_cast at b
  rw [c.coe_int, hz, map_mul, map_natCast, ← mul_sub, norm_mul] at b
  rw [← inv_mul_le_iff₀ (by exact_mod_cast h.pos)]
  exact (mul_le_mul_of_nonneg_right (nat_lower K u) (norm_nonneg _)).trans b

variable (r)

lemma agree (h : Setting P p) :
    ∃ z : ℕ → E, ∀ᶠ j in atTop, ∀ u a, Spot P p r j u a → (a : E) = u * z j := by
  let ok (j) := 2 * (D p r j * B p j) < c.base ^ v p j
  have g (j) : ∃ z : E, ok j → ∀ u a, Spot P p r j u a → (a : E) = u * z := by
    by_cases ex : ∃ w b, Spot P p r j w b
    swap; · exact ⟨0, fun _ u a ha => (ex ⟨u, a, ha⟩).elim⟩
    obtain ⟨w, b, hb⟩ := ex
    refine ⟨(b : E) / w, fun slack u a ha => ?_⟩
    have eq : w * a - u * b = 0 := by
      by_contra ne
      have red : c.red (v p j) (w * a - u * b) = 0 := by
        simp only [map_sub, map_mul, map_natCast, ha.red, hb.red]
        ring
      refine slack.not_ge ((c.spacing red ne).trans ?_)
      push_cast
      refine (House.house_sub_le ..).trans ?_
      rw [house_nat_mul, house_nat_mul, mul_comm (D p r j), two_mul]
      exact add_le_add
        (mul_le_mul hb.small ha.low (house_nonneg _) (B_pos _ _).le)
        (mul_le_mul ha.small hb.low (house_nonneg _) (B_pos _ _).le)
    rw [← mul_div_assoc, eq_div_iff (by exact_mod_cast hb.pos.ne'), mul_comm (a : E)]
    exact_mod_cast sub_eq_zero.mp eq
  choose z hz using g
  exact ⟨z, ((((D_rate p r).mul (B_rate p)).const_mul two_pos).lt (spacingRate p)
    h.uniqueRoom).mono hz⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel
