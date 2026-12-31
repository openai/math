module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Roster.Rig
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.DepthAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Ladder.LadderMix
import OAI.NumberTheory.Langlands.TapePrimes
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.OnCuts

/-!
# Roster rigging laws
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

lemma rank (B w) : (r.S B w).rank = r.weight * B.mass := by
  rw [(r.mixer B w).rank_total, weight, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_assoc]; exact congrArg _ ((h.phase i).tape.rankS B _)

lemma sound [LengthComplete R.G] [HaveTapeDepth] (B) : (r.ladder B).Sound := by
  let d (i) : Ladder P r.motion.retained B :=
    ⟨fun w => r.slot B w i,
      fun p u w => (r.tape i).radS p B (u + r.offset i) (w + r.offset i)⟩
  have inf := infinite_of_isSparse_compl h.valid.sparse
  refine Ladder.mix h.valid.places inf (d := d) ?_ (r.mixer B) (r.rad_has B)
  intro i
  have t := (h.phase i).tape
  have inc := (h.phase i).subset
  refine ⟨h.valid.places, inf, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun hp uv vw => t.radS_trans _ (inc hp) (add_le_add_left uv _) (add_le_add_left vw _)
  · intro p q u v z w hp hq uv uz diff
    exact t.radS_comm _ (inc hp) (inc hq) (add_le_add_left uv _) (add_le_add_left uz _)
      (by simpa using diff)
  · intro p u w hp le
    exact (Bundle.map_genIso_iff ..).mpr (t.sharp _ (inc hp) (add_le_add_left le _)).generic
  · intro p u w hp le
    have k := t.lower B (inc hp) (add_le_add_left le (r.offset i))
    rw [add_sub_add_right_eq_sub] at k
    exact k
  · intro p u w hp le
    have k := t.depth.capture (inc hp) B (add_le_add_left le (r.offset i))
    rw [add_sub_add_right_eq_sub] at k
    exact k

variable {p : Nat.Primes} {u w a b : ℝ} {j : ℤ}

lemma res_comm (le : C ≤ B) (hp : p ∈ r.motion.retained) (hw : u ≤ w) :
    r.rad B p u w ≫ₐ r.res B C w = r.res B C u ≫ₐ r.rad C p u w :=
  ((r.rad_has B p u w).seq (r.res_has B C w)).eq ((r.res_has B C u).seq (r.rad_has C p u w))
    fun i => (h.phase i).tape.radS_res ((h.phase i).subset hp) le (add_le_add_left hw _)

lemma restrict_comm (le : C ≤ B) (hp : p ∈ r.motion.retained) (hw : u ≤ w) :
    r.radial B p u w ≫ₐ r.restrict B C w = r.restrict B C u ≫ₐ r.radial C p u w := by
  rw [Bundle.map_seq_map, Bundle.map_seq_map, h.res_comm le hp hw]

lemma cross_epic (hp : p ∈ r.motion.retained) (k : Cross p j B C a b) (w) :
    (r.cross B C w p a b).Epic :=
  (r.cross_has B C w p a b).epic fun i =>
    (h.phase i).tape.cross_epi ((h.phase i).subset hp) k _

lemma cross_zap (hp : p ∈ r.motion.retained) (k : Cross p j B C a b)
    (hw : u ≤ w) (dep : b - a ≤ C.lowerDepth p (w-u)) :
    (P.reduce p a b).map (r.rad B p u w) ≫ₐ r.cross B C w p a b = 0 := by
  apply (((r.mixer B u).red_has _ (r.rad_has B p u w) (P.place p) a b).seq
    (r.cross_has B C w p a b)).zero
  intro i
  have hp := (h.phase i).subset hp
  have t := (h.phase i).tape
  have le := add_le_add_left hw (r.offset i)
  have z := t.lower C hp le k.le (by simpa using dep)
  rw [t.radS_cross hp hp k le, z, Mor.seq_zero]

end Ready

end Roster

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
