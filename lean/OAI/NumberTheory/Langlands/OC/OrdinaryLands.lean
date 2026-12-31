module

public import OAI.NumberTheory.Langlands.OC.Data.BoundedAct
public import OAI.NumberTheory.Langlands.OCGlobal
import OAI.NumberTheory.Langlands.OC.RealizationBasic
import OAI.NumberTheory.Langlands.OC.Mat.BudgetMap

/-!
Admissible matrices land at ordinary places.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

open scoped Ac
open ArithmeticIntersections


variable {s : Scale} {B : Base} {F : LField}

open Divisor

private theorem flatten (m : Divisor s F) (S : Set (Place F)) (h : S.Finite) :
    ∃ n : Divisor s F, ∃ c, m ≤ n ∧ 0 ≤ n ∧ ∀ w ∈ S, n.coeff w = c := by
  let x := m ⊔ 0
  obtain ⟨c,hc⟩ := (h.image x.coeff).bddAbove
  refine ⟨x ⊔ ∑ v ∈ h.toFinset, single s v c, c,
    le_sup_left.trans le_sup_left, le_sup_right.trans le_sup_left, fun w hw => ?_⟩
  rw [coeff_sup, coeff_sum_single (a := fun _ => c) (hv := h.mem_toFinset.mpr hw)]
  exact sup_eq_right.mpr (hc ⟨w,hw,rfl⟩)

namespace Realization

variable [PathAPI] (r : Realization s B)

theorem lands (W : Set B.R.Place)
    (h : ∀ u ∈ W, ∃ E v, u = B.place E v) (F : LField) : r.toData.Lands W F := by
  rintro A C M hm
  constructor
  · obtain ⟨m,b⟩ := hm
    exact ⟨r.twist (m ⊔ 0), (r.good F).twistLaw.nonneg le_sup_right,
      (r.good F).budget (b.mono le_sup_left)⟩
  · intro u hu
    obtain ⟨E,v,rfl⟩ := h u hu
    let G := F ⊔ E
    have l : F ≤ G := le_sup_left
    have k : E ≤ G := le_sup_right
    obtain ⟨m,b⟩ := hm.map (LField.incl l)
    obtain ⟨n,c,le,nn,e⟩ := flatten m _ (Place.finite_fiber (LField.incl k) v)
    rw [← r.full.incl l hm]
    exact ⟨_, c, (r.good G).twistLaw.nonneg nn,
      (r.good G).budget (b.mono le), r.split_below n k v c e⟩

theorem lands_prime (F : LField) : r.toData.Lands (Set.range B.prime) F :=
  r.lands _ (by rintro _ ⟨p,rfl⟩; exact ⟨⊥, .finite (botPrime p), rfl⟩) F

end Realization
end OAI.NumberTheory.Langlands.OC
