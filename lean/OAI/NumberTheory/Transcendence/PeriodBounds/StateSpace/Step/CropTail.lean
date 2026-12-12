module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Crop
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross

/-!
# Charging graded lengths one layer at a time
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace TailExpense

variable {ι : Type}

/-- All digits of the ribbon are on one side. -/
def Flush (B : DigitBand ι) (j : ℤ) : Tail → Prop
  | .low => Vacant (B.high (fun _ => j))
  | .high => Vacant (B.low (fun _ => j))

lemma low (B : DigitBand ι) (j : ℤ) :
    Flush (B.low (fun _ => j)) j .low :=
  (vacant_cuts le_rfl B).2

lemma high (B : DigitBand ι) (j : ℤ) :
    Flush (B.high (fun _ => j)) j .high :=
  (vacant_cuts le_rfl B).1

lemma strip {B : DigitBand ι} {l r : ℤ} {k : ℕ} (w : r - l ≤ k) :
    (Flush B r .low → ∀ i, (B.high (fun _ => l) i).len ≤ k) ∧
    (Flush B l .high → ∀ i, (B.low (fun _ => r) i).len ≤ k) := by
  unfold Flush
  constructor <;> intro h i <;> specialize h i
  · simp only [high_apply, Region.len, Region.high_hi, Region.high_lo] at h ⊢
    omega
  · simp only [low_apply, Region.len, Region.low_hi, Region.low_lo] at h ⊢
    omega

def tip (t : Therm) : Tail → t.Span
  | .low => ⟨t.l, le_rfl, t.le⟩
  | .high => ⟨t.u, t.le, le_rfl⟩

variable [Digit] {A : Arena} [Finite ι] {B : DigitBand ι}

lemma tail_cost {t : Therm} {s : Tail} {j : ℤ} {a : Bond} {x : A (Labels B)}
    (ht : B.Tails t a s j x) {i} (hi : a.delay ≤ i) (hf : Flush B (s.cut j i) s) :
    dist x (A.anchor _ (tip t s)) ≤ a.fee i := by
  cases s
  · obtain ⟨y,h⟩ := ht i hi
    unfold Flush at hf
    rwa [(Vacant.states hf).allEq y (A.anchor _ t.l), Parts.splice_anchor] at h
  · obtain ⟨y,h⟩ := ht i hi
    unfold Flush at hf
    rwa [(Vacant.states hf).allEq y (A.anchor _ t.u), Parts.splice_anchor] at h

/-- A speed bound for the layer. -/
def speed (ι : Type) (k : ℕ) := Real.sqrt (Nat.card ι * (k:ℝ) * Real.log Digit.val)

lemma sqrt_width_le {k} (h : ∀ i, (B i).len ≤ k) :
    √(width (Labels B)) ≤ speed ι k := by
  cases nonempty_fintype ι
  rw [speed, width_labels]
  apply Real.sqrt_le_sqrt
  refine mul_le_mul_of_nonneg_right ?_
    (Real.log_nonneg (by exact_mod_cast Digit.prime.one_lt.le))
  exact (Finset.sum_le_sum (fun i _ => Nat.cast_le (α := ℝ) |>.mpr (h i))).trans
    (by simp [Nat.card_eq_fintype_card])

def cost (ι : Type) (a : Bond) (w : ℝ) (i : ℕ) : ℝ :=
  speed ι 1 * (if a.delay ≤ i then a.fee i else |w| * speed ι 1)

omit [Finite ι] in
lemma cost_nonneg (a : Bond) (w : ℝ) (i : ℕ) : 0 ≤ cost ι a w i := by
  unfold cost speed
  have := a.fee_nonneg i
  split <;> positivity

/-- Absolute deviation from an anchor length. -/
def gap (r : ℝ) (x : A (Labels B)) :=
  |A.length x - A.length (A.anchor (Labels B) r)|

lemma gap_dist (r : ℝ) (x : A (Labels B)) :
    gap r x ≤ √(width (Labels B)) * dist x (A.anchor _ r) :=
  (A.lipschitz_length _).dist_le_mul x (A.anchor _ r)

lemma gap_parts [Arena.Facts] {L H} (p : B.Parts L H) (r : ℝ) (x : A (Labels B)) :
    gap r x ≤ gap r (Arena.gradeQ p.split x) + gap r (Arena.gradeK p.split x) := by
  unfold gap
  rw [← Arena.grade_length p.split x, ← p.splice_anchor, p.length_splice,
    add_sub_add_comm]
  exact abs_add_le ..

variable [DiameterLaw] [A.FlagInterpolation] [A.Fold] {a : Bond} {t : Therm} {w : ℝ}

lemma gap_thin (hw : t.width ≤ w) (s : Tail) (i : ℕ) (h : ∀ j, (B j).len ≤ 1)
    {x : A (Labels B)} (hx : Arena.Caps t.l t.u x)
    (ht : a.delay ≤ i → dist x (A.anchor _ (tip t s)) ≤ a.fee i) :
    gap (tip t s) x ≤ cost ι a w i := by
  refine (gap_dist ..).trans (mul_le_mul (sqrt_width_le h) ?_ dist_nonneg (Real.sqrt_nonneg _))
  split
  · exact ht (by assumption)
  · exact (dist_anchor t hx _).trans
      (mul_le_mul (hw.trans (le_abs_self _)) (sqrt_width_le h)
        (Real.sqrt_nonneg _) (abs_nonneg _))

variable [Arena.Facts] [TailLaw]

lemma gap_tail (hw : t.width ≤ w) (hs : Summable (cost ι a w))
    {s : Tail} {j : ℤ} {x : A (Labels B)} (hx : Arena.Caps t.l t.u x)
    (hf : Flush B j s) (ht : B.Tails t a s j x) :
    gap (tip t s) x ≤ ∑' i, cost ι a w i := by
  obtain ⟨n, hb⟩ := B.eventually_radial.exists
  suffices ∀ i ≤ n + j.natAbs, ∀ {B : DigitBand ι}, B ≤ radial n →
      ∀ {x : A (Labels B)}, Arena.Caps t.l t.u x → B.Tails t a s j x →
        Flush B (s.cut j i) s →
        gap (tip t s) x ≤ (∑' k, cost ι a w k) - ∑ k ∈ Finset.range i, cost ι a w k by
    simpa using this 0 (by omega) hb hx ht (by cases s <;> simpa [Tail.cut] using hf)
  clear x hf hx ht hb
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self =>
    intro B hb x hx ht hf
    have hv : Vacant B := by
      intro k
      have bl : -(n:ℤ) ≤ (B k).lo := (hb k).1
      have bu : (B k).hi ≤ n := (hb k).2
      cases s
      · have h := hf k
        rwa [high_apply, Tail.cut, Region.high_of_le _ (by omega)] at h
      · have h := hf k
        rwa [low_apply, Tail.cut, Region.low_of_ge _ (by omega)] at h
    rw [hv.states.allEq x (A.anchor _ (tip t s)), gap, sub_self, abs_zero]
    exact sub_nonneg.mpr (hs.sum_le_tsum _ (fun _ _ => cost_nonneg ..))
  | of_succ i hi ih =>
    intro B hb x hx ht hf
    let d := s.cut j (i+1)
    let c : ι → ℤ := fun _ => d
    refine (gap_parts (B.cut c) _ _).trans ?_
    rw [Finset.sum_range_succ, sub_add_eq_sub_sub] at ih
    cases s
    · rw [← sub_add_cancel (_ - _) (cost ι a w i)]
      apply add_le_add
      · exact ih ((B.low_le _).trans hb) (hx.gradeQ (Parts.good _))
          (fun k hk => splits_gradeQ _ (ht k hk)) (low _ _)
      · have width : Tail.low.cut j i - d ≤ ((1:ℕ):ℤ) := by
          simp only [d, Tail.cut]; omega
        refine gap_thin hw _ _ ((strip width).1 hf) (hx.gradeK (Parts.good _)) (fun h => ?_)
        rw [← Arena.gradeK_anchor A (B.cut c).split]
        exact (Arena.dist_gradeK ..).trans (tail_cost ht h hf)
    · rw [add_comm, ← sub_add_cancel (_ - _) (cost ι a w i)]
      apply add_le_add
      · exact ih ((B.high_le _).trans hb) (hx.gradeK (Parts.good _))
          (fun k hk => splits_gradeK _ (ht k hk)) (high _ _)
      · have width : d - Tail.high.cut j i ≤ ((1:ℕ):ℤ) := by
          simp only [d, Tail.cut]; omega
        refine gap_thin hw _ _ ((strip width).2 hf) (hx.gradeQ (Parts.good _)) (fun h => ?_)
        rw [← Arena.gradeQ_anchor A (B.cut c).split]
        exact (Arena.dist_gradeQ ..).trans (tail_cost ht h hf)

omit [Arena.Facts] [TailLaw] in
lemma to_step (hw : t.width ≤ w) {x : A (Labels B)} (hx : Arena.Caps t.l t.u x)
    {k : ℕ} (h : ∀ i, (B i).len ≤ k) (j : ℤ) :
    dist x (B.step A t j) ≤ w * speed ι k + w * speed ι k := by
  have e := mul_le_mul hw (sqrt_width_le h) (Real.sqrt_nonneg _) (t.width_nonneg.trans hw)
  refine (dist_triangle x (A.anchor _ t.l) _).trans
    (add_le_add ((dist_anchor t hx (tip _ .low)).trans e) (le_trans ?_ e))
  let p := B.cut (fun _ => j)
  rw [← p.splice_anchor, step, steps, (p.isometry_left _).dist_eq, A.dist_anchor,
    dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr t.le)]
  rw [p.width_eq]
  exact mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left (width_nonneg _))) t.width_nonneg

def radius (ι : Type) (a : Bond) (w : ℝ) :=
  let d := a.delay
  2 * a.fee d + (2 * a.fee d + (w * speed ι (2*d) + w * speed ι (2*d)))

lemma dist_tail (hw : t.width ≤ w) {j : ℤ} {x : A (Labels B)} (hx : Arena.Caps t.l t.u x)
    (hl : B.Tails t a .low j x) (hh : B.Tails t a .high j x) :
    dist x (B.step A t j) ≤ radius ι a w := by
  let d := a.delay
  let l : ι → ℤ := fun _ => j - d
  let r : ι → ℤ := fun _ => j + d
  have lj : l ≤ fun _ => j := fun _ => sub_le_self _ (by positivity)
  have jr : (fun _ => j) ≤ r := fun _ => le_add_of_nonneg_right (by positivity)
  rw [step, ← (B.cut l).splice_steps, steps_cold _ (vacant_cuts lj B).2]
  refine (dist_triangle ..).trans (add_le_add (splitLow_grade (p := B.cut l) (hl d le_rfl)) ?_)
  rw [((B.cut l).isometry_left _).dist_eq, ← ((B.high l).cut r).splice_steps,
    steps_hot _ (vacant_cuts jr (B.high l)).1]
  refine (dist_triangle ..).trans (add_le_add
    (splitHigh_grade (p := (B.high l).cut r) (splits_gradeK (B.cut l) (hh d le_rfl))) ?_)
  rw [(((B.high l).cut r).isometry_right _).dist_eq]
  exact to_step hw
    ((hx.gradeK (Parts.good _)).gradeQ (Parts.good _))
    ((strip (by omega : j + d - (j - d) ≤ ((2*d:ℕ):ℤ))).2 (high _ _)) _

lemma tail_bounds (w : ℝ) (a : Bond) :
    ∃ K : ℝ, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}, t.width ≤ w →
      ∀ {B : DigitBand ι} {x : A (Labels B)}, Arena.Caps t.l t.u x → ∀ j,
      (B.Tails t a .low j x → B.len t x ≤ B.len t (B.step A t j) + K) ∧
      (B.Tails t a .high j x → B.len t (B.step A t j) - K ≤ B.len t x) ∧
      (B.Tails t a .low j x → B.Tails t a .high j x → dist x (B.step A t j) ≤ K) := by
  refine ⟨max (∑' i, cost ι a w i) (radius ι a w), ?_⟩
  have hs : Summable (cost ι a w) := by
    have h := Real.summable_exp_nat_mul_of_ge (neg_neg_of_pos a.rate_pos) (fun _ => le_rfl)
    refine ((h.mul_left a.amp).mul_left (speed ι 1)).congr_atTop ?_
    filter_upwards [eventually_ge_atTop a.delay] with i hi
    rw [cost, ite_eq_left hi, Bond.fee]
  intro A _ _ t hw B x hx j
  let p := B.cut (fun _ => j)
  have q := hx.gradeQ p.good
  have k := hx.gradeK p.good
  refine ⟨fun hl => ?_, fun hh => ?_, fun hl hh => (dist_tail hw hx hl hh).trans (le_max_right ..)⟩
  · have left := (abs_le.mp (gap_tail hw hs q (low _ _)
      (fun i hi => splits_gradeQ p (hl i hi)))).2
    have right := Arena.Upper.length_le k.upper
    rw [Arena.length_anchor] at left
    unfold len
    rw [← Arena.grade_length p.split x]
    rw [show B.step A t j = p.splice _ _ from rfl, p.length_splice,
      Arena.length_anchor, Arena.length_anchor]
    simp only [tip] at left
    linear_combination (left.trans (le_max_left _ (radius ι a w))) + right
  · have right := (abs_le.mp (gap_tail hw hs k (high _ _)
      (fun i hi => splits_gradeK p (hh i hi)))).1
    have left := Arena.Lower.le_length q.lower
    rw [Arena.length_anchor] at right
    unfold len
    rw [← Arena.grade_length p.split x]
    rw [show B.step A t j = p.splice _ _ from rfl, p.length_splice,
      Arena.length_anchor, Arena.length_anchor]
    simp only [tip] at right
    linear_combination right + left + le_max_left (∑' i, cost ι a w i) (radius ι a w)

end TailExpense

theorem TailBoundLaw.of_prerequisites [DiameterLaw] [Arena.Facts] [TailLaw] : TailBoundLaw where
  tail_bounds := TailExpense.tail_bounds

end OAI.NumberTheory.Transcendence.PeriodBounds.DigitBand
