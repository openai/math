module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Rise
public import OAI.NumberTheory.Langlands.AG.ChowDegree

/-!
# Base case: the point
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto
open AG _root_.CategoryTheory
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]

open Space
variable [Good (pt k)] [CycleAPI k] [ChowPointAPI k]

omit [Orientation k] in
private lemma scalar (x : A (pt k)) : ∃ c : ℚ, algebraMap ℚ _ c = x := by
  have one : ofCH (pt k) (ptClass k) = (1 : A (pt k)) :=
    (pt_duality k).ext ((ofCH_eval _).trans (Op.unit_eval _).symm)
  let c := ptDeg k (x.eval (ptClass k))
  have e := congrArg (ofCH (pt k)) (ptDeg_spec (x.eval (ptClass k)))
  rw [map_smul, one] at e
  exact ⟨c, by rw [Algebra.algebraMap_eq_smul_one]; exact e.trans (ofCH_eval_pt x)⟩

omit [Orientation k] in
private lemma van {x : A (pt k)} {i : ℤ} (h : x.HasDegree i) (hi : i ≠ 0) : x = 0 := by
  have hx := h.eval (ptClass_grade k)
  rw [grade_eq_bot (by intro t; rw [iDim_pt]; omega)] at hx
  have e : x.eval (ptClass k) = 0 := hx
  exact (ofCH_eval_pt x).symm.trans ((congrArg _ e).trans (map_zero (ofCH _)))

lemma seed [ChernAPI k] [FlatBasic k] (S) : Rise (pt k) 0 S where
  smooth := BSmooth.iso (𝟙 _)
  proper := BProper.iso (𝟙 _)
  outside h hi := van h (by rw [Set.mem_Icc] at hi; omega)
  test _ h := (weigh_pt _).symm.trans h
  full := ⟨1, Op.HasDegree.one _, weigh_pt _⟩
  generate {x i} h := by
    cases i with
    | zero =>
      obtain ⟨c,rfl⟩ := scalar x
      exact .const _
    | succ i => rw [van h (by omega)]; exact .zero

end OAI.NumberTheory.Langlands.LatticeModifications.Rialto
