/- Changed for OAI.NumberTheory.EllipticRank: sparse legality / station / port. -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Meter.Lattice
public import OAI.NumberTheory.RankCircuits.NSA.Chain

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Meter

open Growth NSA Tally HX HX.Obj
open scoped Classical

set_option synthInstance.maxSize 4096

variable {G : Scale}

open IPred

variable (s : Grain G)

def atMark (u : IPred s.cell) (t : ℝˢ) : Prop :=
  ∀ i, i ∈ u ↔ s.right i ≤ t

@[legal] theorem legal_atMark : Legal (atMark s) := by unfold atMark; legal

private theorem le {t v u} (m : t ∈ s) (n : v ∈ s)
    (p : atMark s u t) (q : atMark s u v) : t ≤ v := by
  by_contra! lt
  obtain ⟨i,h⟩ := Grain.Inside.exists_has ⟨(Grain.lo_le n).trans_lt lt, Grain.le_hi m⟩
  exact lt.not_ge (h.2.trans ((q i).mp ((p i).mpr (Grain.right_le m h.1))))

private theorem frontier :
    ∃ r : IPred s.cell → ℝˢ, Legal r ∧
      ∀ u t, t ∈ s → atMark s u t → r u = t := by
  have h : ∀ u, ∃ x : ℝˢ, ∀ t, t ∈ s → atMark s u t → x = t := by
    intro u
    by_cases e : ∃ x, x ∈ s ∧ atMark s u x
    · obtain ⟨x,m,p⟩ := e
      exact ⟨x,fun t n q => le_antisymm (le _ m n p q) (le _ n m q p)⟩
    · exact ⟨0,fun t n q => (e ⟨_,n,q⟩).elim⟩
  obtain ⟨r,e⟩ : ∃ r : IPred s.cell ⟶ᵢ ℝˢ, ∀ u t, t ∈ s → atMark s u t → r u = t := by
    unfold atMark at *
    standardize with h
    exact Classical.skolem.mp h
  exact ⟨fun u => r u, by legal, e⟩

theorem telescope (f : ℝˢ → G.R) (l : Legal f := by legal) :
    Scale.sum (fun i => f (s.right i) - f (s.left i)) = f s.hi - f s.lo := by
  obtain ⟨r,lr,e⟩ := frontier s
  let p i := ppred fun j => s.right j < s.right i
  have h j i : j ∈ p i ↔ s.right j < s.right i := mem_ppred (by legal) j
  have chain := sum_chain p (by simp [h])
    (by simp only [h]; exact fun _ _ _ => lt_trans)
    (by simp only [h,not_lt]; exact fun _ _ a b => s.right_injective (b.antisymm a))
    (fun u => f (r u))
  have bot : atMark s emptyP s.lo := fun i => by simp [not_le.mpr (s.lo_lt_right i)]
  have top : atMark s fullP s.hi := fun i => by simp [s.right_le_hi i]
  rw [e _ _ s.hi_mem top, e _ _ s.lo_mem bot] at chain
  rw [← chain]
  apply congrArg; funext i
  have a : atMark s (p i) (s.left i) := fun j =>
    (h j i).trans ⟨Grain.le_left (s.right_mem j), fun t => t.trans_lt (s.left_lt_right i)⟩
  have b : atMark s (plus i (p i)) (s.right i) := fun j => by
    rw [mem_plus,h]
    rw [le_iff_eq_or_lt,s.right_injective.eq_iff]
  rw [e _ _ (s.left_mem i) a,e _ _ (s.right_mem i) b]

end OAI.NumberTheory.RankCircuits.SQ.Meter
