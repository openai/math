module

public import OAI.NumberTheory.Langlands.LatticeModifications.Arrangement
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Eta
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
noncomputable section

/-! # Block decompositions

Two blocks of rank-one steps with the same balanced histogram.
The first (active) block is taken in dominant steps, the second
(passive) in antidominant steps.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Arrangement

variable {n : ℕ} {E Leg : Type}
  (a : Arrangement n E Leg) (J : Leg → Bool) (m : E → ℕ)

/-- Active or passive sublist. -/
def part (d : Bool) : List Leg := a.order.filter fun i => J i == d

def Blocks : Prop := ∀ d, Step.Balanced m ((a.part J d).map a.step)

def Grouped : Prop := a.order = a.part J true ++ a.part J false

def eta (i : Leg) : Cochar n E := (a.step i).eta (J i)

lemma mem_part (d) (i : Leg) : i ∈ a.part J d ↔ J i = d := by simp [part,a.mem]

lemma part_nodup (d) : (a.part J d).Nodup := a.nodup.filter _

lemma part_perm : a.order.Perm (a.part J true ++ a.part J false) := by
  apply List.perm_ext_iff_of_nodup a.nodup _ |>.mpr
  · simp [a.mem,mem_part]
  · rw [List.nodup_append']
    refine ⟨a.part_nodup _ _,a.part_nodup _ _,fun i hi hj => ?_⟩
    rw [mem_part] at hi hj
    exact Bool.false_ne_true (hj.symm.trans hi)

lemma grouped_of {l r : List Leg} (e : a.order = l ++ r)
    (hl : ∀ i ∈ l, J i = true) (hr : ∀ i ∈ r, J i = false) :
    a.part J true = l ∧ a.part J false = r ∧ a.Grouped J := by
  have el : a.part J true = l := by
    rw [part,e,List.filter_append,List.filter_eq_self.mpr (by simpa using hl),
      List.filter_eq_nil_iff.mpr (by simpa using hr),List.append_nil]
  have er : a.part J false = r := by
    rw [part,e,List.filter_append,List.filter_eq_nil_iff.mpr (by simpa using hl),
      List.filter_eq_self.mpr (by simpa using hr),List.nil_append]
  exact ⟨el,er,(by rw [Grouped,el,er,e])⟩

namespace Blocks

variable {a J m}

theorem part_sum (h : a.Blocks J m) (d : Bool) :
    ((a.part J d).map (a.eta J)).sum =
      if d then Step.blockMu n m else -Step.blockMu n m := by
  rw [← (h d).sum_eta,List.map_map]
  congr 1
  exact List.map_congr_left fun i hi => by simp [eta,(mem_part ..).mp hi]

lemma order_sum (h : a.Blocks J m) : (a.order.map (a.eta J)).sum = 0 := by
  rw [((a.part_perm J).map _).sum_eq,List.map_append,List.sum_append,h.part_sum,h.part_sum]
  simp

variable [Fintype Leg]

theorem sum_eta (h : a.Blocks J m) : ∑ i, a.eta J i = 0 := by
  classical
  rw [show Finset.univ = a.order.toFinset by ext; simp [a.mem],
    List.sum_toFinset _ a.nodup,h.order_sum]

theorem active_sum (h : a.Blocks J m) :
    ∑ i ∈ Finset.univ.filter (fun i => J i = true), a.eta J i = Step.blockMu n m := by
  classical
  rw [show Finset.univ.filter (fun i => J i = true) = (a.part J true).toFinset by
    ext; simp [mem_part]]
  rw [List.sum_toFinset _ (a.part_nodup ..),h.part_sum]
  rw [ite_eq_left rfl]

end Blocks
end OAI.NumberTheory.Langlands.LatticeModifications.Arrangement
