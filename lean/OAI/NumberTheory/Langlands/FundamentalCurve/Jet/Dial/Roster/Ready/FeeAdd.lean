module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.DialAdd
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Ready.RigReady
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Fee
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.RedPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP

/-!
# Adding fees across bands
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

namespace Roster

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {ι : Type} [Fintype ι]
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {r : Roster P L G ι} {B C : Box L}

namespace Ready

variable (h : r.Ready)
include h
variable [LengthComplete R.G]
variable {D : Box L} {p : Nat.Primes} {u w : ℝ} {U : (r.S B w).Cut}

variable (g : Fuse.Pair B C D) (hp : p ∈ r.motion.retained) (le : u ≤ w)
    (x : r.Splits B w U)
include g hp le x

lemma toll_add (a b) :
    (r.ladder B).toll p u w a b U =
      (r.ladder C).toll p u w a b ((r.restrict B C w).push U) +
      (r.ladder D).toll p u w a b ((r.restrict B D w).push U) := by
  have := h.valid.places.spec hp
  refine (h.red_packing g hp w a b).gap_add ⟨?_, ?_, ?_⟩ ?_
  · exact (P.spec p).push_sp_le _ _ _ (r.S C w) _ le_rfl
  · exact (P.spec p).push_sp_le _ _ _ (r.S D w) _ le_rfl
  · simp only [PrimePlaces.sp, Specialization.rk_sp]
    rw [h.rk_add g x, mul_add]
  · refine (h.red_packing g hp u a b).range (h.red_packing g hp w a b) ?_ ?_ ?_
    · simp only [PrimePlaces.reduce, Place.deg_reduce]
      rw [← (r.S B u).rank_eq_rk, ← (r.S C u).rank_eq_rk, ← (r.S D u).rank_eq_rk,
        h.rank, h.rank, h.rank, g.mass, mul_add, mul_add]
    · rw [← AF.map_seq, ← AF.map_seq]
      exact congrArg _ (h.res_comm g.left hp le)
    · rw [← AF.map_seq, ← AF.map_seq]
      exact congrArg _ (h.res_comm g.right hp le)

lemma fee_add [HaveTapeDepth] (v : (r.S B w).Visible U) :
    (r.ladder B).fee p u w U =
      (r.ladder C).fee p u w ((r.restrict B C w).push U) +
      (r.ladder D).fee p u w ((r.restrict B D w).push U) := by
  obtain ⟨b,s₁,s₂,s₃⟩ : ∃ b, B.upperDepth p (w-u) ≤ b-0 ∧
      C.upperDepth p (w-u) ≤ b-0 ∧ D.upperDepth p (w-u) ≤ b-0 := by
    simp only [sub_zero]
    exact ⟨_, le_max_left _ _, le_max_of_le_right (le_max_left _ _),
      le_max_of_le_right (le_max_right _ _)⟩
  rw [← (h.sound _).toll_deep hp le s₁ v,
    ← (h.sound _).toll_deep hp le s₂ (v.push (r.S C w) (r.res B C w)),
    ← (h.sound _).toll_deep hp le s₃ (v.push (r.S D w) (r.res B D w))]
  exact h.toll_add g hp le x 0 b

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
