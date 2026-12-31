module

import Mathlib.Tactic.Ring

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Plan
public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Shape

/-!
# Tariff: score and determinant costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

/-- One-lane tape. Indexed by tree paths (newest step first) and slots. -/
abbrev Tape (b : ℕ) (A : Type) := List (Option (Fin (2*b))) → Fin (2*b) → A

/-- Ranks read and losses per insertion, and in the two-lane case
also per normal comparison. Intended piecewise constant. Losses are in
log units *before* phase and generation scaling. -/
structure Tariff (T : MeterTree) where
  read : T.Lane → Tape T.b ℕ
  loss : T.Lane → Tape T.b ℝ
  normal : ℕ
  normalLoss : ℝ

/-- Sign of the degree change in a normal comparison: +left −right. -/
def sign (T : MeterTree) (l : T.Lane) : ℝ := if l.val then -1 else 1

/-- Insertion record weighted by gaps, through depth L. -/
def record (g : T.Edge → ℝ) (L : ℕ) (r : T.Lane → Tape T.b ℕ) : ℝ :=
  ∑ e : T.Edge with e.path.length < L, g e * r e.lane e.path e.slot

/-- Nuisance term, per rank read in a normal comparison. -/
def overhead (g : T.Dial) (L : ℕ) : ℝ :=
  (∑ e : T.Edge with e.path.length < L, g.1 e * T.sign e.lane) -
  ∑ q : T.Pool with T.level q ≤ L, g.2 q

def score (g : T.Dial) (L : ℕ) (F : T.Tariff) : ℝ :=
  overhead g L * F.normal - record g.1 L F.read

/-- Sum of pool weights. -/
def loads (T : MeterTree) (q : ℝ) (L : ℕ) : ℝ :=
  ∑ x : T.Pool with T.level x ≤ L, q⁻¹ ^ T.level x

/-- Weighted sum of losses in one lane. -/
def tally {b : ℕ} (q : ℝ) (L : ℕ) (f : Tape b ℝ) : ℝ :=
  ∑ n : Fin L, q⁻¹ ^ n.val *
    ∑ w : List.Vector (Option (Fin (2*b))) n, ∑ j, f w.1 j

def cost (q : ℝ) (L : ℕ) (F : T.Tariff) : ℝ :=
  T.loads q L * F.normalLoss + ∑ l, tally q L (F.loss l)

/-! ### Auxiliary formulas -/

lemma loads_eq (q : ℝ) {L : ℕ} (hL : L ≤ T.N) :
    T.loads q L = 1 + Fintype.card T.Lane * T.B * q⁻¹ *
      ∑ n : Fin L, (((T.B:ℝ)+1) * q⁻¹) ^ n.val := by
  have h := pools_sum_short (fun k => q⁻¹ ^ k) hL
  rw [loads, h, Finset.mul_sum]
  simp only [pow_zero, nsmul_eq_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  refine congrArg (1+·) (Finset.sum_congr rfl (fun n _ => ?_))
  rw [mul_pow, pow_succ]
  ring

private lemma tally_edges (q : ℝ) {L : ℕ} (hL : L ≤ T.N)
    (f : T.Lane → Tape T.b ℝ) :
    ∑ e : T.Edge with e.path.length < L, q⁻¹ ^ e.path.length * f e.lane e.path e.slot =
      ∑ l, tally q L (f l) := by
  rw [edges_sum_short _ hL, Finset.sum_comm]
  simp [tally, edgeAt, Finset.mul_sum]
def Tariff.ticket (F : T.Tariff) (q t : ℝ) : T.Ticket where
  delta e := T.sign e.lane * F.normal - F.read e.lane e.path e.slot
  normalDelta _ := - (F.normal : ℝ)
  loss e := (t * q⁻¹ ^ e.path.length) * F.loss e.lane e.path e.slot
  normalLoss x := (t * q⁻¹ ^ T.level x) * F.normalLoss

lemma Tariff.bill (F : T.Tariff) (g : T.Dial) {L : ℕ} (hL : L ≤ T.N) (q t s : ℝ) :
    MeterTree.bill g (F.ticket q t) s L = score g L F + (s * t) * cost q L F := by
  simp only [MeterTree.bill, ticket, score, overhead, record, cost, loads]
  rw [← tally_edges _ hL]
  simp only [mul_sub, mul_neg, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  simp only [←mul_assoc, ← Finset.sum_mul]
  simp only [mul_assoc, ← Finset.mul_sum]
  ring

lemma score_add (g g' : T.Dial) (L) (F) :
    score (g+g') L F = score g L F + score g' L F := by
  simp only [score, overhead, record, Prod.fst_add, Prod.snd_add, Pi.add_apply,
    add_mul, Finset.sum_add_distrib]
  ring

lemma score_smul (g : T.Dial) (a : ℝ) (L) (F) :
    score (a • g) L F = a * score g L F := by
  simp only [score, overhead, record, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
    smul_eq_mul, mul_assoc, ← Finset.mul_sum]
  ring

lemma record_cut (g : T.Edge → ℝ) {L L' : ℕ} (hL : L ≤ L')
    (r : T.Lane → Tape T.b ℕ) :
    record (fun e => if e.path.length < L then g e else 0) L' r =
      record g L r := by
  rw [record, record, Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h : e.path.length < L
  · rw [ite_eq_left (h.trans_le hL), ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]
    simp

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
