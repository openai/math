/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Collision.Seam
public import OAI.NumberTheory.RankCircuits.Assembly.Ledger
public import OAI.NumberTheory.RankCircuits.Assembly.Invoice

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


namespace Layout
open ScaleSeq St SQ Eng


variable {I E : Type} (L : Layout I E) {ε : ℝˢ}
local notation "ι" => z.main.G.ofReal
local notation "Q" j:max => L.board z j ε

variable (z) (p : Pace ε)
include p

lemma dot_cap (K : ℝ) (fee : 1000 * overhead z ≤ K) (j : L.d.Reg) (i) :
    Capped (1000 * (Q j).blemish z.torque ε i)
      (L.d.pulse j * (K * (L.slot i).blemish)) := by
  apply AlmostLE.of_le
  change _ ≤ std (_ * _)
  rw [Board.blemish,board_p,board_s,std_mul,mul_div_assoc,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (by standardize; exact (L.d.pulse_range _).1.le)
  have e := (div_le_iff₀ (sq_pos_of_pos p.1)).mpr (tax_cell p (L.slot i) z)
  apply (mul_le_mul_of_nonneg_left e (by norm_num)).trans
  generalize overhead z = x at *
  standardize
  exact (mul_assoc ..).symm.le.trans
    (mul_le_mul_of_nonneg_right fee (Strip.blemish_pos _).le)

variable [Fintype I]

lemma dot_bill (K : ℝ) (fee : 1000 * overhead z ≤ K) (j : L.d.Reg) :
    Capped (1000 * (Q j).j z.torque ε)
      (L.d.pulse j * (K * L.blemish)) := by
  rw [Board.j,blemish,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
  exact Capped.sum _ fun i _ => dot_cap z L p K fee j i

omit [PlaceAPI]



omit p in
private lemma hyper_sum {J : Type} (s : Finset J) (f : J → ℝ) :
    std (∑ i ∈ s, f i) = ∑ i ∈ s, std (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; rfl
  | insert i s h ih => rw [Finset.sum_insert h,Finset.sum_insert h,std_add,ih]


lemma board_h (j : L.d.Run) :
    (Q j).h ε = std (L.d.load j * L.moment (-1/2)) := by
  rw [Board.h,moment,Finset.mul_sum,hyper_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [board_p,board_s,Strip.slot_nu _ p.1,Strip.moment_minus,Recipe.pulse]
  have pos := p.1
  standardize with pos
  field_simp
  ring

lemma board_v (j : L.d.Run) :
    (Q j).v ε = std (L.d.load j * L.moment (1/2)) := by
  rw [Board.v,moment,Finset.mul_sum,hyper_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [board_p,board_s,Strip.slot_mu _ p.1,Strip.moment_plus,Recipe.pulse]
  have pos := p.1
  standardize with pos
  field_simp
  ring


lemma echo_bill (K : ℝ) (big : 3200 ≤ K) (j : L.d.Run) :
    Capped ((1+100*(4*L.blur z)) * (Q j).h ε * (Q j).v ε)
      (L.d.load j ^ 2 * (L.cover + K * L.error z.E.θ)) := by
  apply AlmostLE.of_le
  change _ ≤ std (_ * _)
  rw [board_h z L p,board_v z L p,blur]
  generalize z.E.θ = θ
  standardize
  have t := L.error_nonneg θ
  unfold error cover at *
  linear_combination (L.d.load j ^ 2) * (mul_le_mul_of_nonneg_right big t)
