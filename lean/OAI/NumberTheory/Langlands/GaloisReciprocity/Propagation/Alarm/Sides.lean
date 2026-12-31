module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Alarm
import Mathlib.Analysis.Complex.ExponentialBounds
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Scale
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Atlas
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Board
import OAI.Analysis.Langlands.Growth.Tropical

/-! # Sides at alarm parameters -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

open Real WeightMonodromy Incidence

namespace Alarm
variable (a : Alarm)

abbrev N := Fin a.p.N

abbrev scale : Incidence.Scale where
  R := a.p.R
  τ := a.p.e 8000
  H := a.p.R ^ 8192
  d := a.p.e 8192

lemma scale_valid : a.scale.Valid := by
  have lo : exp (-a.scale.R) ≤ a.p.e 65536 := by
    rw [← a.exp_neg]
    exact exp_le_exp.mpr (neg_le_neg a.t_le)
  have hi : a.p.R ^ 65536 ≤ exp a.scale.R := by
    rw [a.calibrate]; exact exp_le_exp.mpr a.t_le
  constructor
  · exact a.radius
  all_goals tropical [lo, hi, a.p.large]

lemma tiny : a.scale.ε ≤ a.p.e 7500 := by
  unfold Incidence.Scale.ε
  tropical [a.p.large]

lemma vol : a.scale.vol = 1 := mul_inv_cancel₀ (pow_pos a.p.pos _).ne'

def low (j : a.N) : Side a.d.K.G :=
  ⟨⟨Schedule.x j, Schedule.x j + a.step⟩, Finset.univ⟩

def high (i : a.N) : Side a.d.K.G :=
  ⟨⟨Schedule.y a.d.t i, Schedule.y a.d.t i + a.span⟩, Finset.univ⟩

private lemma density (I : Seg) :
    (⟨I, Finset.univ⟩ : Side a.d.K.G).density = 1 := by
  rw [Side.density, Finset.card_univ, Nat.card_eq_fintype_card, div_self (by positivity)]


private lemma exp_small {x : ℝ} (h : x ≤ 1) : exp x ≤ 4 :=
  (exp_le_exp.mpr h).trans (by linarith [Real.exp_one_lt_d9])

variable (j : a.N)

lemma low_span : (a.low j).I.span = a.step := add_sub_cancel_left _ _

lemma low_pos : (a.low j).I.Pos := lt_add_of_pos_right _ a.step_pos

lemma low_lo : 0 ≤ (a.low j).I.lo := (Schedule.seq j).1

lemma low_hi : (a.low j).I.hi ≤ 1 := by
  change Schedule.x j + a.step ≤ _
  linarith [(Schedule.seq j).2, a.step_le]

lemma low_exp : exp (a.low j).I.hi ≤ 4 := exp_small (a.low_hi j)

lemma low_vert : a.step ≤ (a.low j).vert ∧ (a.low j).vert ≤ 4 := by
  rw [Side.vert, show (a.low j).density = 1 from a.density _, mul_one]
  refine ⟨le_trans ?_ (a.low_pos j).cost_lower.le, (Seg.cost_lt_exp_hi _).le.trans (a.low_exp j)⟩
  rw [a.low_span]
  exact le_mul_of_one_le_left a.step_pos.le (one_le_exp (a.low_lo j))

lemma low_ok : a.scale.Low (a.low j) where
  pos := a.low_pos j
  labels := Finset.univ_nonempty
  lo := (neg_nonpos.mpr a.p.pos.le).trans (a.low_lo j)
  hi := (a.low_hi j).trans (by tropical [a.p.large])
  span := by
    rw [a.low_span]
    exact (exp_small (a.step_le.trans (by norm_num))).trans (by tropical [a.p.large])
  fit := by
    rw [a.vol, Side.lowOrd]
    tropical unfold [Schedule.a] [a.low_vert j, a.low_exp j, a.p.large, a.p.num, a.p.n]


variable (i : a.N)

lemma high_hi : (a.high i).I.hi ≤ 1 + -a.d.t := by
  change Schedule.x i - a.d.t - a.step + 3*a.step ≤ _
  linarith [(Schedule.seq i).2, a.step_le]

lemma high_exp : exp (a.high i).I.hi ≤ 4 * a.p.e 65536 := by
  apply (exp_le_exp.mpr (a.high_hi i)).trans
  rw [exp_add, a.exp_neg]
  exact mul_le_mul_of_nonneg_right (exp_small le_rfl) (a.p.pos_e _).le

lemma high_horiz : (a.high i).horiz = a.span := by
  rw [Side.horiz, show (a.high i).density = 1 from a.density _, mul_one]
  exact add_sub_cancel_left _ _

lemma high_ok : a.scale.High (a.high i) where
  pos := lt_add_of_pos_right _ a.span_pos
  labels := Finset.univ_nonempty
  lo := by
    change -a.p.R ≤ Schedule.x i - a.d.t - a.step
    nlinarith only [(Schedule.seq i).1, a.tLarge, a.sq, a.step_le]
  hi := (a.high_hi i).trans ((by linarith [a.tLarge] : 1 + -a.d.t ≤ 0).trans a.p.pos.le)
  fit := by
    rw [a.vol, Side.highOrd, a.high_horiz]
    tropical unfold [Schedule.a] [a.high_exp i, a.p.large, a.p.num, a.p.n]

lemma strong : a.scale.Strong (a.low j) (a.high i) := by
  rw [Incidence.Scale.Strong, a.vol, Side.lowOrd, Side.highOrd, a.high_horiz]
  tropical unfold [Schedule.a]
    [a.high_exp i, a.low_vert j, a.p.large, a.p.num, a.p.n]


lemma band {x y q}
    (hx : x ∈ (a.low j).I) (hy : y ∈ (a.high i).I) (h : |y + q - x| ≤ exp (-(a.d.t^2))) :
    q ∈ Schedule.band a.d.t j i := by
  change Schedule.x j ≤ x ∧ x < Schedule.x j + a.step at hx
  change Schedule.x i - a.d.t - a.step ≤ y ∧
    y < Schedule.x i - a.d.t - a.step + 3*a.step at hy
  obtain ⟨l, r⟩ := abs_le.mp (h.trans a.precision)
  constructor <;> linarith only [hx, hy, l, r]

private lemma sep {s t : Side a.d.K.G} (h : s.I.hi ≤ t.I.lo) :
    Disjoint s.region t.region :=
  Set.disjoint_left.mpr (fun _ hx hy => (hx.1.2).not_ge (h.trans hy.1.1))

variable {i j}

lemma low_disj (h : i ≠ j) : Disjoint (a.low i).region (a.low j).region := by
  wlog lt : i < j generalizing i j
  · exact (this h.symm ((lt_or_gt_of_ne h).resolve_left lt)).symm
  apply a.sep
  change Schedule.x i + a.step ≤ Schedule.x j
  linarith only [Schedule.step lt, a.step_pos]

lemma high_disj (h : i ≠ j) : Disjoint (a.high i).region (a.high j).region := by
  wlog lt : i < j generalizing i j
  · exact (this h.symm ((lt_or_gt_of_ne h).resolve_left lt)).symm
  apply a.sep
  change Schedule.x i - a.d.t - a.step + 3*a.step ≤ Schedule.x j - a.d.t - a.step
  linarith only [Schedule.step lt, a.step_pos]

open Finset


def board : Board where
  R := a.p.R
  marks := univ.biUnion fun i => (a.low i).I.endpoints ∪ (a.high i).I.endpoints

lemma modest : a.board.Modest := by
  have card : a.board.marks.card ≤ a.p.N * 4 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _i : a.N, 4 := sum_le_sum fun i _ => (card_union_le ..).trans
        (add_le_add (Seg.card_endpoints _) (Seg.card_endpoints _))
      _ = _ := by simp
  have c : (a.board.marks.card : ℝ) ≤ a.p.N * 4 := by exact_mod_cast card
  constructor
  · change _ ≤ a.p.R; tropical [a.p.large]
  · exact mul_le_mul_of_nonneg_right (by norm_num) a.p.pos.le
  · change (_:ℝ) ≤ exp (20*a.p.R)
    apply c.trans
    linarith [a.p.num, a.p.pos, add_one_le_exp (20*a.p.R)]

lemma mark_low (j) : a.board.Marks (a.low j).I :=
  a.board.marks_of_subset fun _ h => mem_biUnion.mpr
    ⟨j, mem_univ _, mem_union.mpr (Or.inl h)⟩

lemma mark_high (i) : a.board.Marks (a.high i).I :=
  a.board.marks_of_subset fun _ h => mem_biUnion.mpr
    ⟨i, mem_univ _, mem_union.mpr (Or.inr h)⟩

end Alarm

