module
public import OAI.NumberTheory.Langlands.PairSamples
import OAI.NumberTheory.Langlands.Price.CompareBasic
import OAI.NumberTheory.Langlands.Price.IntegralBasic
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.Price.IntegralDegree
import OAI.NumberTheory.Langlands.PriceRay

/-! # Ticket value from zeroth cohomology -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {C : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
variable {P : Price C} {H : AF C.ac E}

private lemma sign_ray (j : ℤ) : ray (-j) = (-1:ℂ) ^ j := by
  induction j using Int.induction_on with
  | zero => simp
  | succ j ih =>
    rw [zpow_add₀ (by norm_num),zpow_one, Int.cast_add, Int.cast_one, neg_add,
      ray_add,ray_neg 1,ray_one,map_neg,map_one,ih]
  | pred j ih =>
    rw [zpow_sub₀ (by norm_num),zpow_one, Int.cast_sub, Int.cast_one, sub_eq_add_neg,
      neg_add,neg_neg,ray_add_one,ih]
    ring

variable (h : P.Zeroth H) (X : C)
include h

private lemma piece (j : ℤ) :
    (((-1 : ℝ) ^ j * len E (obs H X j) : ℝ) : ℂ) =
      P.Z (P.lower (-j) X) - P.Z (P.lower (-(↑(j+1:ℤ))) X) := by
  have t := P.piece_ioc (-(↑(j+1:ℤ))) (-j) X
  have pure : P.Icc (-j) (-j) _ := ⟨by
    convert (h.integral.high_iff_ge (k := -(j+1))).mp (by rw [Int.cast_neg]; exact t.1)
    push_cast; ring, t.2⟩
  have le : -(↑(j+1:ℤ)) ≤ -(j:ℝ) := by push_cast; linarith
  rw [P.add (P.cut_lower le X).ext,add_sub_cancel_right,P.pure_Z pure,P.mass_piece le,
    h.length_obs,sign_ray]
  unfold Price.J; push_cast; ring


private lemma between {a b : ℤ} (le : a ≤ b) :
    ((∑ j ∈ Finset.Ico a b, (-1 : ℝ) ^ j * len E (obs H X j) : ℝ) : ℂ) =
      P.Z (P.lower (-a) X) - P.Z (P.lower (-b) X) := by
  induction b, le using Int.leInduction with
  | base => simp
  | succ n le ih =>
    have s : Finset.Ico a (n+1) = insert n (Finset.Ico a n) := by
      ext; simp only [Finset.mem_Ico,Finset.mem_insert]; omega
    rw [s, Finset.sum_insert (by simp), Complex.ofReal_add, piece h X, ih]
    abel

lemma credit :
    ((∑ᶠ j, (-1 : ℝ) ^ j * len E (obs H X j) : ℝ) : ℂ) = P.Z X := by
  obtain ⟨l,hl⟩ := (h.counts X).1.bddBelow
  obtain ⟨u,hu⟩ := (h.counts X).1.bddAbove
  obtain ⟨a,al,ha⟩ := P.J_left X l
  obtain ⟨b,ub,hb⟩ := P.J_right X (max (u+1) a)
  rw [finsum_eq_sum_of_support_subset _ (s := Finset.Ico a b) ?_,
    between h _ (by omega), P.Z_zero (P.lower_zero (P.J_eq_zero_iff.mp hb)),
    P.add (P.cut (-a) X).ext,P.Z_zero (P.upper_zero ((P.J_eq_mass_iff a).mp ha))]
  · abel
  · intro j hj
    have h' : len E (obs H X j) ≠ 0 := fun e => hj (mul_eq_zero_of_right _ e)
    have : l ≤ j := hl h'
    have : j ≤ u := hu h'
    exact Finset.mem_Ico.mpr (by omega)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
