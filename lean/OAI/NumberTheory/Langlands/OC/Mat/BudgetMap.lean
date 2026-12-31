module

public import OAI.NumberTheory.Langlands.OC.Mat.BudgetSize
public import OAI.NumberTheory.Langlands.OC.Divisor.DivisorMap

/-!
# Budget and base extension

Log size and canonical divisors simply pull back. Admissibility and budgets
both ascend and descend.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

namespace Mat

open Divisor

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}
variable {X Y Z W : Space s} {M M' : Mat X Y F}


variable {E : LField} (f : F →+* E)

lemma size_map (M : Mat X Y F) (i) (v : Place E) :
    (M.map f).size i v = M.size i (v.restrict f) := by
  simp only [size,map_apply,Matrix.map_apply,Place.abv_restrict]

lemma logSize_map (M : Mat X Y F) : (M.map f).logSize = rawMap f M.logSize := by
  funext i v
  simp only [rawMap,logSize,size_map]

lemma admissible_map : (M.map f).Admissible ↔ M.Admissible := by
  have q (i) : total ((M.map f).logSize i)⁺ = total (M.logSize i)⁺ := by
    rw [logSize_map]
    exact total_map f ((M.raster_logSize i).sup .zero).finite
  simp only [admissible_iff,q]

lemma Admissible.map (h : M.Admissible) : (M.map f).Admissible :=
  (admissible_map f).mpr h

lemma Admissible.divisor_map (h : M.Admissible) :
    (M.map f).divisor = M.divisor.map f := by
  apply (h.map f).rep.unique
  rw [logSize_map]
  exact h.rep.map f

lemma Fits.map (h : M.Fits d) : (M.map f).Fits (rawMap f d) :=
  Eventually.mono h fun _ hi v y x ↦
    (v.abv_restrict f _).symm.trans_le (hi _ y x)

lemma Budget.map (h : M.Budget m) : (M.map f).Budget (m.map f) := by
  obtain ⟨g,d,r,hd⟩ := h
  exact ⟨g,_,r.map f,hd.map f⟩

lemma budget_map : (M.map f).Budget (m.map f) ↔ M.Budget m := by
  refine ⟨fun h ↦ ?_,fun h ↦ h.map f⟩
  by_cases hz : ∀ᶠ i in s.U, M i = 0
  · exact (budget_zero h.grade m).congr (hz.mono fun _ hi ↦ hi.symm)
  have ha := (admissible_map f).mp h.admissible
  apply ha.budget.mono
  rw [← Divisor.map_le_map f, ← ha.divisor_map f]
  refine h.divisor_le ((Ultrafilter.eventually_not.mpr hz).mono fun i hi q ↦ hi ?_)
  ext y x
  apply f.injective
  rw [Matrix.zero_apply,map_zero]
  exact congrArg (fun m ↦ m y x) q

end Mat

end OAI.NumberTheory.Langlands.OC
