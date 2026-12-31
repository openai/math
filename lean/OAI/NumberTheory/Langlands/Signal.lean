module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TorsionRanked
public import OAI.NumberTheory.Langlands.Sq.SqSquare
import OAI.Combinatorics.Langlands.GapInf
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Deg

/-! # Joint signal strength for torsion objects -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Sq
open ArithmeticIntersections Arith

variable {R : Arith} {X Y : R.C} (q : Sq X Y)

lemma deg_pull (V : Sb Y) : R.deg (q.pull V).obj = R.deg q.lo.obj + R.deg V.obj := by
  have hl : q.lo = q.hi.incl.push q.proj.ker := by rw [lo,q.pull_eq,Mor.pull_bot]
  rw [q.pull_eq, hl, R.deg_push_of_monic q.hi.incl_monic,
    R.deg_push_of_monic q.hi.incl_monic, R.deg_pull_of_epic q.proj_epic]

lemma gap_pull_tors [IsTorsion X] [IsTorsion Y] (U V : Sb Y) :
    gap (q.pull U) (q.pull V) = gap U V := by
  rw [gap, ← q.pull_inf, rk_sb, rk_sb, deg_pull, deg_pull, add_sub_add_left_eq_sub]
  rfl
end Sq

namespace ArithmeticIntersections.Arith

open Combinatorics.Langlands

variable {R : Arith} {X X' : R.C} [IsTorsion X]
variable {ι : Type*} {Y Y' : ι → R.C}
variable (s : Finset ι) (f : (i : ι) → Mor X (Y i))

/-- Signal strength of a family of arrows (degree sent). -/
def signal : ℝ := gap ⊤ (s.inf fun i => (f i).ker)

lemma signal_eq :
    signal s f = R.deg X - rk (s.inf fun i => (f i).ker) := by
  rw [signal,gap,rk_sb_top,top_inf_eq]

lemma signal_seq_le (z : (i : ι) → Mor X (Y' i))
    (h : ∀ i ∈ s, ∃ u, f i ≫ₐ u = z i) :
    signal s z ≤ signal s f := by
  apply gap_anti_right
  apply Finset.inf_mono_fun
  intro i hi
  obtain ⟨_,e⟩ := h i hi
  rw [← e]
  rw [← Mor.pull_bot,← Mor.pull_bot,Mor.seq_pull]
  exact Mor.pull_mono _ bot_le

variable [∀ i, IsTorsion (Y i)]

lemma signal_via [IsTorsion X']
    (z : (i : ι) → Mor X' (Y' i))
    (p : Sq X X') (v : ∀ i, Sq (Y i) (Y' i))
    (h : ∀ i ∈ s, p.Square (v i) (f i) (z i)) :
    gap p.hi (s.inf fun i => (f i).ker) ≤ signal s z + ∑ i ∈ s, rk (v i).lo := by
  let k := s.inf fun i => (z i).ker
  apply (gap_triangle p.hi (p.pull k) _).trans
  apply add_le_add
  · rw [Sq.hi,p.gap_pull_tors]
    exact le_rfl
  refine (gap_finset_inf_right ..).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have : (z i).push k ≤ ⊥ := by
    rw [Mor.push_le_iff,Mor.pull_bot]
    exact Finset.inf_le hi
  have r := rk_mono ((h i hi).push_le_iff.mp this)
  rw [rk_sb,R.deg_push] at r
  exact r

lemma signal_le_seq (g : (i : ι) → Mor (Y i) (Y' i)) :
    signal s f ≤ signal s (fun i => f i ≫ₐ g i) + ∑ i ∈ s, rk (g i).ker := by
  let k := s.inf fun i => (f i ≫ₐ g i).ker
  refine (gap_triangle ⊤ k _).trans (add_le_add_right ?_ _)
  refine (gap_finset_inf_right ..).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  have : (f i).push k ≤ (g i).ker := by
    rw [Mor.push_le_iff,← Mor.pull_bot, ← Mor.seq_pull,Mor.pull_bot]
    exact Finset.inf_le hi
  have r := rk_mono this
  rw [rk_sb,R.deg_push] at r
  exact r

end ArithmeticIntersections.Arith
end OAI.NumberTheory.Langlands
