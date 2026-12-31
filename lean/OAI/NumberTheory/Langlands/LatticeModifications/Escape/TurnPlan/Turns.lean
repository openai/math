module

public import OAI.NumberTheory.Langlands.LatticeModifications.Escape.Mix
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# The contraction of radial growth by turns

Numerical heart of P4 `tor:zero`. We extend the tied-depth infimum `I` to a single
profile allowing one variable per direction and digit, plus a final boxing depth.

We streamline the argument to a finite contraction via turns with no derivatives:
* For positive weights use an *ordered* simplex of depths, turn one digit all the
  way to final depth (via small turn + concavity). Then activate a later turn at
  a possibly much larger scale; the bound carried between is a radial **upper**
  bound.
* For negative weights we arrange simultaneous turns (here meaning all digits can
  turn in close succession on the same scale).
* So one micro turn expands one digit by step `h` and contracts slopes there by
  `q = p-1`. A batch is a group of digits activated at the same scale.
* Combine all directions by concavity to find one direction where we start
  discounted due to equal-depth boxing. `p` large means we end discounted too.
  The scales used can be enormous, but one discounted radial upper bound results,
  at a uniform new scale.
* Iterate finitely.

This yields the needed consequence, a sublinear upper bound at **fixed** large
depths uniformly for sufficiently late tags. The recession claim itself also
follows (all sufficiently large fixed depths).
-/

open Filter Finset

namespace OAI.NumberTheory.Langlands.LatticeModifications.Escape
noncomputable section
variable {I D : Type*}

/-- Activation plan. Root directions `I`; digits in those directions `D` in total.
The repetition indices need not be minimal; skipping/dummy digits OK. -/
public structure TurnPlan (I D : Type*) where
  K : ℕ
  hk : 0 < K
  dir : D → I
  batch : D → ℕ
  micro : D → ℕ
  batch_lt : ∀ d, batch d < K
  micro_lt : ∀ d, micro d < K
  start : D → ℝ
  low : ∀ d, 1 ≤ K * start d
  high : ∀ d, start d ≤ 1/2

namespace TurnPlan
variable (P : TurnPlan I D) [DecidableEq I]

@[expose] public section

abbrev Tuple (D : Type*) := Option D → ℝ

/-- Boxing coordinate `none`, all other coordinates common. -/
def box (t s : ℝ) : Tuple D
  | none => t
  | some _ => s

/-- Tuple before batch b. -/
def pre (t : ℝ) (i : I) (b : ℕ) : Tuple D
  | none => t
  | some d => if P.dir d = i ∧ b ≤ P.batch d then P.start d * t else t

/-- Micro prefix with active digits increased by `h`. -/
def mid (t h : ℝ) (i : I) (b j : ℕ) : Tuple D
  | none => t
  | some d => P.pre t i b d +
    if P.dir d = i ∧ P.batch d = b ∧ P.micro d < j then h else 0

/-- Turn comparison. Exterior bound can use *all* variables lowered by `h`. -/
def Turn (q : ℝ) (f : Tuple D → ℝ) (t : ℝ) (i : I) (b : ℕ) : Prop :=
  ∃ h : ℝ, 0 < h ∧ P.K * h < t ∧ h ≤ t/2 ∧
    ∀ j < P.K, let x := P.mid t h i b j
      q * (f (P.mid t h i b (j+1)) - f x) ≤ f x - f (fun d => x d - h)

end

/-- Hypotheses for `sublinear`. `L` may for example be the filter of possible profiles
with increasingly late tags, with no need to pointwise select profiles. -/
public structure Works (q : ℝ) (L : Filter (Tuple D → ℝ)) : Prop where
  mix : ∀ᶠ f in L, Mix f
  flat : ∀ t s : ℝ, 0 < t → t/2 ≤ s → s ≤ t →
    ∀ᶠ f in L, f (box t s) ≤ f (box s s)
  turns : ∀ i, ∀ b < P.K, ∀ r : ℝ, ∃ t : ℝ, r ≤ t ∧ ∀ᶠ f in L, P.Turn q f t i b

section

local notation "K" => (P.K : ℝ)
omit [DecidableEq I] in
private lemma kp : 0 < K := by exact_mod_cast P.hk
omit [DecidableEq I] in
private lemma ko : 1 ≤ K := by exact_mod_cast (P.hk : 1 ≤ _)

variable {t h : ℝ} {i : I} {b : ℕ}

private lemma plow (ht : 0 < t) (d : Option D) : t ≤ K * P.pre t i b d := by
  cases d with
  | none => exact le_mul_of_one_le_left ht.le P.ko
  | some d =>
    rw [pre]
    split
    · rw [← mul_assoc]
      exact le_mul_of_one_le_left ht.le (P.low d)
    · exact le_mul_of_one_le_left ht.le P.ko

private lemma ppos (ht : 0 < t) : Pos (P.pre t i b) :=
  fun d => pos_of_mul_pos_right (ht.trans_le (P.plow ht d)) P.kp.le

private lemma mlow (ht : 0 < t) (hh : 0 < h) (j : ℕ) (d : Option D) :
    t ≤ K * P.mid t h i b j d := by
  refine le_trans (P.plow (i := i) (b := b) ht d) (mul_le_mul_of_nonneg_left ?_ P.kp.le)
  cases d with
  | none => exact le_rfl
  | some d => rw [mid]; split <;> linarith

private lemma mhigh (ht : 0 < t) (hh : h ≤ t/2) (j : ℕ) :
    P.mid t h i b j ≤ box t t := by
  rintro (_|d)
  · exact le_rfl
  rw [mid, box, pre]
  split_ifs with g g' g'
  · nlinarith [P.high d]
  · nlinarith [P.high d]
  · exact (g ⟨g'.1, le_of_eq g'.2.1.symm⟩).elim
  · simp

/-- After all digits in batch have turned once, tuple dominates mixing in fraction
`h / t` of the next stage. -/
private lemma finishes (ht : 0 < t) (hh : 0 < h) (d : Option D) :
    h / t * P.pre t i (b+1) d + (1-h/t) * P.pre t i b d ≤ P.mid t h i b P.K d := by
  rcases d with _|d
  · simp [pre,mid]; linarith
  rw [mid, pre, pre]
  have sf : 0 ≤ P.start d * t :=
    mul_nonneg (pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (P.low d)) P.kp.le).le ht.le
  have mn := mul_nonneg (div_nonneg hh.le ht.le) sf
  have hdiv := div_mul_cancel₀ h ht.ne'
  by_cases g : P.dir d = i
  · rcases lt_trichotomy (P.batch d) b with hb|hb|hb
    · simp [g, ne_of_lt hb, show ¬b+1 ≤ P.batch d by omega, not_le.mpr hb]
      linear_combination
    · simp [g, hb, P.micro_lt]
      linear_combination mn + hdiv
    · simp [g, show b+1 ≤ P.batch d by omega, hb.le, ne_of_gt hb]
      linear_combination
  · simp [g]; linear_combination

variable {q U : ℝ} {f : Tuple D → ℝ}

omit [DecidableEq I] in
private lemma ex_loss (ht : 0 < t) (hp : Mix f) (hh : 0 < h) (hs : K * h < t)
    (x : Tuple D) (xl : ∀ d, t ≤ K * x d) (xf : f x ≤ U * t) :
    f x - f (fun d => x d - h) ≤ K * h * U := by
  have xp : Pos x := fun d => pos_of_mul_pos_right (ht.trans_le (xl d)) P.kp.le
  let y d := x d - h
  have yp : Pos y := fun d => sub_pos.mpr (lt_of_mul_lt_mul_left (hs.trans_le (xl d)) P.kp.le)
  have c0 : 0 ≤ K * h / t := by positivity
  have b := hp.scale xp yp (a := 1-K*h/t)
    (sub_nonneg.mpr ((div_le_one ht).mpr hs.le)) (sub_le_self _ c0)
    (fun d => by
      change _ ≤ x d - h
      apply le_of_mul_le_mul_left _ ht
      linear_combination h * xl d - x d * div_mul_cancel₀ (K*h) ht.ne')
  change f x - f y ≤ _
  linear_combination b + (K*h/t) * xf + U * div_mul_cancel₀ (K*h) ht.ne'

private lemma cost (ht : 0 < t) (hp : Mix f) (hq : 0 < q)
    (hv : f (box t t) ≤ U * t) (hturn : P.Turn q f t i b) :
    f (P.pre t i (b+1)) ≤ f (P.pre t i b) + K^2 / q * U * t := by
  obtain ⟨h, hh, hs, hf, hb⟩ := hturn
  let m := P.mid t h i b
  have mp (j) : Pos (m j) := fun d =>
    pos_of_mul_pos_right (ht.trans_le (P.mlow ht hh j d)) P.kp.le
  have acc (j) (hj : j ≤ P.K) : q * (f (m j) - f (P.pre t i b)) ≤ j * (K * h * U) := by
    induction j with
    | zero =>
      have mw : m 0 = P.pre t i b := by
        funext d
        cases d <;> simp [m, mid, pre]
      simp [mw]
    | succ j ih =>
      have b0 : q * (f (m (j+1)) - f (m j)) ≤ K*h*U :=
        (hb j hj).trans <| P.ex_loss ht hp hh hs _ (P.mlow ht hh j)
          ((hp.mono (mp j) (P.mhigh ht hf j)).trans hv)
      push_cast
      linear_combination b0 + ih (by omega)
  have mix := hp (P.ppos ht) (P.ppos ht) (mp P.K)
    (div_nonneg hh.le ht.le) (sub_nonneg.mpr ((div_le_one ht).mpr (by linarith)))
    (by linarith) (P.finishes ht hh)
  have incr : q * (h/t * (f (P.pre t i (b+1)) - f (P.pre t i b))) ≤ K^2*h*U := by
    linear_combination q*mix + acc P.K le_rfl
  rw [← sub_le_iff_le_add']
  apply le_of_mul_le_mul_left _ (mul_pos hq (div_pos hh ht))
  rw [mul_assoc]
  refine incr.trans (le_of_eq ?_)
  field_simp

end

section

local notation "K" => (P.K : ℝ)
variable {q a U s : ℝ} {L : Filter (Tuple D → ℝ)}
variable (works : P.Works q L)
include works

private lemma extend (i : I) (b : ℕ) (r : ℝ) (G : (Tuple D → ℝ) → Prop) (hr : 0 < r)
    (hrf : ∀ᶠ f in L, G f → f (P.pre r i b) ≤ a*r) :
    ∀ᶠ t in atTop, ∀ᶠ f in L, G f → f (P.pre t i b) ≤ a*t := by
  filter_upwards [eventually_ge_atTop r] with t hrt
  filter_upwards [hrf, works.mix] with f hrf hp hf
  apply hp.bound_mul (P.ppos hr) (P.ppos (hr.trans_le hrt)) hr hrt _ (hrf hf)
  rintro (_|d)
  · rw [pre, pre, mul_comm]
  · rw [pre, pre]; split <;> linear_combination

private lemma propagate (hq : 0 < q)
    (hU : ∀ᶠ t in atTop, ∀ᶠ f in L, f (box t t) ≤ U*t)
    (hs : 0 < s) (i : I) :
    ∀ᶠ t in atTop, ∀ᶠ f in L, f (P.pre s i 0) ≤ a*s →
      f (box t t) ≤ (a + K^3 / q * U)*t := by
  have chain (b : ℕ) (hb : b ≤ P.K) :
      ∀ᶠ t in atTop, ∀ᶠ f in L, f (P.pre s i 0) ≤ a*s →
        f (P.pre t i b) ≤ (a + b*(K^2 / q * U))*t := by
    induction b with
    | zero =>
      apply P.extend works _ _ _ _ hs
      exact Eventually.of_forall (by intro f hf; simpa)
    | succ b ih =>
      obtain ⟨r, hr⟩ := eventually_atTop.1 <|
        (eventually_gt_atTop (0:ℝ)).and (hU.and (ih (by omega)))
      obtain ⟨t, ht, hh⟩ := works.turns i b hb r
      obtain ⟨ht', ha, hj⟩ := hr t ht
      apply P.extend works _ _ _ _ ht'
      filter_upwards [ha, hj, hh, works.mix] with f ha hj hh hp hf
      push_cast
      linear_combination P.cost ht' hp hq ha hh + hj hf
  filter_upwards [chain P.K le_rfl] with t h
  filter_upwards [h] with f h hf
  have z := h hf
  have pt : P.pre t i P.K = box t t := by
    funext d; cases d with
    | none => rfl
    | some d => simp [box, pre, not_le.mpr (P.batch_lt d)]
  rw [pt] at z
  linear_combination z

variable [Fintype I] [Nonempty I]

/-- Radial averaging discount, positive (in nonempty finite dimension). -/
@[expose] public def discount (I : Type*) [Fintype I] : ℝ := (1:ℝ) / 2 / Fintype.card I

local notation "n" => (Fintype.card I : ℝ)
local notation "r" => (1 - discount I)

omit [DecidableEq I] works in
private lemma bounds : 1/2 ≤ r ∧ r < 1 := by
  have : 1 ≤ n := by exact_mod_cast (Fintype.card_pos (α := I))
  unfold discount
  constructor
  · rw [le_sub_comm, div_le_iff₀ (by linarith)]
    linarith
  · exact sub_lt_self _ (by positivity)

private lemma pick (ht : 0 < s) :
    ∀ᶠ f in L, ∃ i, f (P.pre s i 0) ≤ f (box (r*s) (r*s)) := by
  obtain ⟨hl,hg⟩ := bounds (I := I)
  filter_upwards [works.flat s (r*s) ht (by nlinarith) (by nlinarith), works.mix]
    with f fl hp
  have bd (j : Option D) :
      ∑ i, P.pre s i 0 j ≤ n * box s (r*s) j := by
    cases j with
    | none => simp [box, pre]
    | some d =>
      calc
        _ ≤ ∑ i : I, (s - if P.dir d = i then s/2 else 0) := sum_le_sum fun i _ => by
          simp only [pre, Nat.zero_le, and_true]
          split
          · nlinarith [P.high d]
          · simp
        _ = n*s - s/2 := by simp [sum_sub_distrib]
        _ = _ := by
          have : n ≠ 0 := by exact_mod_cast (Fintype.card_ne_zero (α := I))
          rw [box, discount]
          field_simp
  obtain ⟨i, hi⟩ := hp.pick _ (fun _ => P.ppos ht) bd
  exact ⟨i, hi.trans fl⟩

private def Slope (L : Filter (Tuple D → ℝ)) (u : ℝ) : Prop :=
  ∀ᶠ t in atTop, ∀ᶠ f in L, f (box t t) ≤ u*t

private lemma contract (hq : 0 < q) (hU : Slope L U) :
    Slope L ((r + K^3 / q)*U) := by
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 hU
  obtain ⟨s, hs⟩ := exists_gt (max 0 (2*s₀))
  rw [max_lt_iff] at hs
  have hu := hs₀ (r*s) (by nlinarith [(bounds (I := I)).1])
  unfold Slope
  filter_upwards [eventually_all.2 (P.propagate (a := r*U) works hq hU hs.1)] with t ht
  filter_upwards [eventually_all.2 ht, P.pick works hs.1, hu] with f g pick hu
  obtain ⟨i, hi⟩ := pick
  rw [add_mul]
  apply g i
  linear_combination hi + hu

/-- Uniform inward slope falls to zero. -/
public theorem sublinear (hq : 0 < q) (hq' : K^3/q < discount I)
    (hs : 0 < s) (small : ∀ᶠ f in L, f (box s s) ≤ a*s) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ t in atTop, ∀ᶠ f in L, f (box t t) ≤ ε*t := by
  have base : Slope L a := by
    filter_upwards [eventually_ge_atTop s] with t ht
    filter_upwards [works.mix, small] with f hp hf
    refine hp.bound_mul ?_ ?_ hs ht ?_ hf
    · rintro (_|_) <;> exact hs
    · rintro (_|_) <;> exact hs.trans_le ht
    · rintro (_|_) <;> rw [box, box, mul_comm]
  set c := r + K^3/q
  have it (m : ℕ) : Slope L (c^m*a) := by
    induction m with
    | zero => simpa using base
    | succ m ih =>
      rw [pow_succ', mul_assoc]
      exact P.contract works hq ih
  obtain ⟨m, hm⟩ : ∃ m : ℕ, c^m*a ≤ ε := by
    by_cases ha : 0 < a
    · obtain ⟨m,h⟩ := exists_pow_lt_of_lt_one (div_pos hε ha)
        (show c < 1 by unfold c; linarith)
      exact ⟨m, le_of_lt ((lt_div_iff₀ ha).mp h)⟩
    · exact ⟨0, by simp; linarith⟩
  filter_upwards [it m, eventually_ge_atTop 0] with t ht ht'
  filter_upwards [ht] with f hf
  exact hf.trans (mul_le_mul_of_nonneg_right hm ht')

end
end TurnPlan
end
end OAI.NumberTheory.Langlands.LatticeModifications.Escape
