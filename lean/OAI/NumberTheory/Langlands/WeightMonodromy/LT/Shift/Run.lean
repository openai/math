module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift.Onset
import OAI.NumberTheory.Langlands.PagesOverlap

/-!
# Limit of trials

All scales and layouts may vary; passing to the session eliminates
all defect costs. This file constructs the two frames and applies the
gap, conditionally on norm transport for greedy sums.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift

open Panel _root_.Filter Real
open scoped Topology

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {I J : Type} [Fintype I] [Fintype J] {τ : Type} {U : UFrame τ}
variable {b B A : ℝ} {e : τ → ℝ}

namespace Run

variable (U) (t : ∀ n, Trial K I J b B A (e n))

abbrev outer : Session U (fun n => (t n).Ω × (t n).Ξ) where
  b n := (t n).p
  size := .of_forall fun n => by rw [(t n).norm]; norm_num

abbrev active : Session U (fun n => (t n).Ω) where
  b n := { (t n).p with panel := (t n).p.panel.left }
  size := (outer U t).size

lemma outer_bound : Bound (outer U t) A :=
  ⟨fun n => (t n).cap, fun n => (t n).norm⟩

lemma inner_bound : Bound (active U t) A := by
  refine ⟨fun n => ?_, fun n => (t n).norm⟩
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (t n).p.panel.rate_nonneg) (t n).cap
  exact log_le_log (by exact_mod_cast Nat.card_pos) (by
    rw [Nat.card_prod]; exact_mod_cast Nat.le_mul_of_pos_right _ Nat.card_pos)

variable {U} (he : Tendsto e U.f (𝓝 0))

include he

lemma low (i) : (active U t).Clean (fun n => ((t n).low i).map) :=
  clean he fun n => (t n).cleanLow i

lemma high (j) : (active U t).Clean (fun n => ((t n).high j).map) :=
  clean he fun n => (t n).cleanHigh j

lemma edge (i j) : (active U t).Clean (fun n => ((t n).edge i j).map) :=
  clean he fun n => ((t n).edge i j).small

lemma fst (i j) :
    (active U t).Refines (fun n => ((t n).edge i j).map)
      (fun n => ((t n).low i).map) (fun _ => Prod.fst) :=
  refines he fun n => ((t n).edge i j).fst

lemma snd (i j) :
    (active U t).Refines (fun n => ((t n).edge i j).map)
      (fun n => ((t n).high j).map) (fun _ => Prod.snd) :=
  refines he fun n => ((t n).edge i j).snd

abbrev Tracks :=
  ∀ n i, ((t n).low i).ι → Reading (t n).Ω

variable (U)

def image (r : Tracks t) (i) :=
  (active U t).eval (fun n => ((t n).low i).map) (fun n a => (r n i a).point)

def drop (r : Tracks t) (i) :=
  (active U t).eval (fun n => ((t n).low i).map) (fun n a => (r n i a).negPoint)

def constraints (j) :=
  (active U t).eval (fun n => ((t n).high j).map) (fun n a => ((t n).u j a).point)

variable {U} [BookAPI] [Session.API]

lemma cross (j i) :
    0 ≤ pairing (constraints U t j) (drop U t (fun n => (t n).x) i) := by
  have h := inner_bound U t
  rw [constraints, drop,
    ← (active U t).spec.refines (edge t he i j) (high t he j) (snd t he i j) (h.pos _),
    ← (active U t).spec.refines (edge t he i j) (low t he i) (fst t he i j) (h.neg _)]
  simp only [Function.comp_def]
  exact pair_nn he (edge t he i j) (h.pos _) (h.neg _) fun n _ => (t n).cross i j _ _

lemma guard (i) :
    0 ≤ pairing ((active U t).book (fun n => (t n).z.point))
      (drop U t (fun n => (t n).x) i) := by
  have h := inner_bound U t
  rw [drop, ← (active U t).spec.eval_book (low t he i) (h.global _)]
  refine pair_nn tendsto_const_nhds (low t he i) (h.pos _) (h.neg _) ?_
  intro n a _ Y
  rw [pairing_comm, Book.pairing_negPoint, pairing_comm, Book.pairing_of_le _ ((t n).guard i a)]
  simp

def hole (U : UFrame τ) := (active U t).book (fun n => (t n).hole.point)
def offset (U : UFrame τ) := (active U t).book (fun n => (t n).aux)

omit he [BookAPI] in
lemma budget :
    coneAdd ((active U t).book (fun n => (t n).z.point))
      (coneAdd ((active U t).book (fun _ => BookPoint.const (-1))) (hole t U)) =
    offset t U := by
  have h := inner_bound U t
  have hm : (active U t).Mild (fun n => (t n).hole.negPoint) :=
    h.mild fun n => by rw [Reading.energy_negPoint]; exact sub_le_self _ ((t n).hole.part.mass_nonneg)
  rw [hole, (active U t).book_add h.back (h.global _) hm (.of_forall fun n Y => by
    rw [Reading.negPoint, Book.map_shift, coneAdd_comm])]
  exact (active U t).book_add (h.global _) hm (h.mild fun n => (t n).bounded)
    (.of_forall fun n => (t n).balance)

omit he in
lemma cost : dist (hole t U) 0 ^ 2 ≤ B := by
  have h := inner_bound U t
  rw [hole, ← pairing_self]
  conv_rhs => rw [← one_mul B, ← h.mass]
  refine (active U t).book_pair_upper (h.global _) (h.global _) tendsto_const_nhds
    (.of_forall fun n Y => ?_)
  rw [pairing_self, Book.dist_zero_sq, book_rate, Reading.energy_point, mul_assoc]
  exact mul_le_mul_of_nonneg_left (t n).budget ((len _).nonneg _)

lemma mark : dist ((active U t).book (fun n => (t n).dest.point)) 0 ^ 2 =
    Fintype.card I * b := by
  rw [← pairing_self, (active U t).book_energy (c := Fintype.card I * b),
    (inner_bound U t).mass, one_mul]
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => by
    rw [Real.dist_eq, Reading.energy_point]; exact (t n).mark) he

variable [Session.FrameAPI]

theorem minimum [Nonempty I]
    (move : ∀ l,
      dist (pile (image U t (fun n => (t n).x)) l) 0 ≤
      dist (pile (image U t (fun n => (t n).y)) l) 0) :
    Fintype.card I * b ≤ B := by
  have h := inner_bound U t
  refine le_trans (gap
    (h.sides (low t he) he (fun i n => (t n).x i) (fun _ n => (t n).feeBefore _))
    (h.sides (low t he) he (fun i n => (t n).y i) (fun _ n => (t n).feeAfter _))
    move (cross t he) (guard t he) ?_ (budget t) ?_ (mark t he)) (cost t)
  · exact h.support (fun n => (t n).high) (high t he) (fun _ => h.pos _)
      (h.mild fun n => (t n).bounded) he (fun n => (t n).source)
  · exact h.support (fun n => (t n).low) (low t he) (fun _ => h.neg _)
      (h.global _) he (fun n => (t n).target)

end Run
end OAI.NumberTheory.Langlands.WeightMonodromy.LT.Shift
