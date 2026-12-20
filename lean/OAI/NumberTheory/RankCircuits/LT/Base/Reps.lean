module
public import OAI.NumberTheory.RankCircuits.LT.Base.Good
public import OAI.NumberTheory.RankCircuits.LT.Base.Scale

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT
open XL Seed North Filter Topology
open scoped Classical

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] {r : Row}
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace Spot
variable {p : Nat.Primes} (v : Spot K (some p))

open Metric IsUltrametricDist

private def pick (s : Set v.F) : v.F := if 0 ∈ s then 0 else if h : s.Nonempty then h.choose else 0

def round (x : v.F) : v.F := v.pick (ball x 1)

@[simp] lemma round_zero : v.round 0 = 0 := by simp [round, pick]

lemma round_ball (x : v.F) : x ∈ ball (v.round x) 1 := by
  rw [mem_ball_comm]
  unfold round pick
  split
  · assumption
  · rw [dite_eq_left (nonempty_ball.mpr one_pos)]
    exact Set.Nonempty.some_mem _

lemma round_eq {x y : v.F} (h : x ∈ ball y 1) : v.round x = v.round y :=
  congrArg v.pick (ball_eq_of_mem h).symm

@[simp] lemma round_round (x : v.F) : v.round (v.round x) = v.round x :=
  (v.round_eq (v.round_ball x)).symm

private lemma ball_int {x y : v.F} (hx : x ∈ ball y 1) (hy : ‖y‖ ≤ 1) : ‖x‖ ≤ 1 := by
  rw [mem_ball, dist_eq_norm] at hx
  simpa using (norm_add_le_max (x-y) y).trans (max_le hx.le hy)

private lemma finite_reps : {x : v.F | ‖x‖ ≤ 1 ∧ v.round x = x}.Finite := by
  obtain ⟨s,_,hs,h⟩ := v.int_compact.finite_cover_balls one_pos
  refine (hs.image v.round).subset ?_
  rintro x ⟨hx,rfl'⟩
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (h (mem_int.mpr hx))
  exact ⟨y,hy,(v.round_eq hxy).symm.trans rfl'⟩

def reps : Finset v.F := v.finite_reps.toFinset

lemma mem_reps {x : v.F} : x ∈ v.reps ↔ ‖x‖ ≤ 1 ∧ v.round x = x := by simp [reps]

lemma reps_norm {x : v.F} (hx : x ∈ v.reps) : ‖x‖ ≤ 1 := (v.mem_reps.mp hx).1

@[simp] lemma zero_mem_reps : 0 ∈ v.reps := by simp [mem_reps]

lemma round_mem {x : v.F} (hx : ‖x‖ ≤ 1) : v.round x ∈ v.reps :=
  v.mem_reps.mpr ⟨v.ball_int (mem_ball_comm.mp (v.round_ball x)) hx, v.round_round x⟩

lemma round_eq_of_mem {x y : v.F} (hy : y ∈ v.reps) (h : x ∈ ball y 1) : v.round x = y :=
  (v.round_eq h).trans (v.mem_reps.mp hy).2

lemma reps_sep {x y : v.F} (hx : x ∈ v.reps) (hy : y ∈ v.reps) (h : ‖x - y‖ < 1) : x = y :=
  (v.mem_reps.mp hx).2.symm.trans (v.round_eq_of_mem hy (by rwa [mem_ball,dist_eq_norm]))

lemma reps_cover {x : v.F} (hx : ‖x‖ ≤ 1) : ∃! y, y ∈ v.reps ∧ ‖x - y‖ < 1 :=
  ⟨v.round x, ⟨v.round_mem hx, by rw [← dist_eq_norm]; exact v.round_ball x⟩,
    fun _ h => (v.round_eq_of_mem h.1 (by rw [mem_ball,dist_eq_norm]; exact h.2)).symm⟩

private lemma reps_measure (μ : Measure v.F) [IsAddHaarMeasure μ] :
    μ ↑v.int = v.reps.card * μ (ball 0 1) := by
  have e : (v.int : Set v.F) = ⋃ y : v.reps, ball (y : v.F) 1 := by
    ext x
    rw [Set.mem_iUnion]
    exact ⟨fun hx => ⟨⟨_,v.round_mem (mem_int.mp hx)⟩,v.round_ball x⟩,
      by rintro ⟨y,h⟩; exact mem_int.mpr (v.ball_int h (v.reps_norm y.property))⟩
  rw [e, measure_iUnion _ (fun _ => measurableSet_ball), tsum_fintype]
  · rw [Finset.sum_congr rfl (fun y _ => μ.addHaar_ball_center _ 1)]
    simp
  · exact fun y z h => Set.disjoint_left.mpr fun _ hy hz =>
      h (Subtype.ext ((v.round_eq_of_mem y.property hy).symm.trans (v.round_eq_of_mem z.property hz)))

lemma int_pi (h : Good K p) : ((v.pi : v.F) * ·) '' v.int = ball 0 1 := by
  ext x
  rw [mem_ball_zero_iff, h.bound]
  constructor
  · rintro ⟨y,hy,rfl⟩
    rw [norm_mul, coe_pi]
    exact mul_le_of_le_one_right (norm_nonneg _) (mem_int.mp hy)
  · intro hx
    refine ⟨x / v.pi, mem_int.mpr ?_, mul_div_cancel₀ _ v.pi.ne_zero⟩
    rwa [norm_div, coe_pi, div_le_one v.norm_p_pos]

lemma card_reps (h : Good K p) : v.reps.card = v.size := by
  let μ : Measure v.F := addHaar
  have hs : v.size ≠ 0 := (lt_trans zero_lt_one v.one_lt_size).ne'
  have he := v.measure_mul μ v.pi.ne_zero v.int
  rw [v.int_pi h, pi_mass, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast] at he
  have hh : (v.reps.card : ℝ≥0∞) = v.size := by
    have hp : 0 < μ (ball 0 1) := isOpen_ball.measure_pos μ (nonempty_ball.mpr one_pos)
    apply (ENNReal.mul_left_inj hp.ne' measure_ball_lt_top.ne).mp
    rw [← reps_measure, he, ENNReal.mul_inv_cancel_left (by positivity) (by simp)]
  exact_mod_cast hh
