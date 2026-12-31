module

public import OAI.NumberTheory.Langlands.OC.Small
public import OAI.NumberTheory.Langlands.OC.TameBasic

/-!
# Local matrices and sufficiently large extensions
-/

public section

namespace OAI.NumberTheory.Langlands.OC

open Filter

variable (p : ℕ) [Fact p.Prime]

instance : (stages p).NeBot := by unfold stages; infer_instance

theorem stages_eventually_mem (x : QpBar p) : ∀ᶠ E in stages p, x ∈ E := by
  rw [stages, eventually_map]
  filter_upwards [eventually_ge_atTop ({x} : Finset (QpBar p))] with S hS
  exact IntermediateField.subset_adjoin _ _ (hS (Finset.mem_singleton_self _))

theorem stages_eventually_finite :
    ∀ᶠ E : IntermediateField ℚ_[p] (QpBar p) in stages p, FiniteDimensional ℚ_[p] E := by
  rw [stages, eventually_map]
  refine .of_forall fun S => ?_
  exact IntermediateField.finiteDimensional_adjoin (fun x _ => Algebra.IsIntegral.isIntegral x)

theorem stages_eventually_ge (F : IntermediateField ℚ_[p] (QpBar p))
    [FiniteDimensional ℚ_[p] F] : ∀ᶠ E in stages p, F ≤ E := by
  obtain ⟨S, hS⟩ : F.FG := IntermediateField.essFiniteType_iff.mp inferInstance
  rw [← hS, stages, eventually_map]
  filter_upwards [eventually_ge_atTop S] with T hT
  exact IntermediateField.adjoin.mono _ _ _ hT

namespace Mat

theorem small_admission {s : Scale} : Admission (s := s) (R := QpBar p) Small where
  grade h := h.grade
  congr h e := by
    refine ⟨tame_admission.congr h.toTame e, ?_⟩
    filter_upwards [h.fixed] with E hE
    filter_upwards [hE, e] with i hi e
    rwa [← e]
  zero g := by
    refine ⟨tame_admission.zero g, ?_⟩
    exact .of_forall fun E => .of_forall fun _ _ _ => E.zero_mem
  ofFn g _ := by
    refine ⟨tame_admission.ofFn g _, ?_⟩
    refine .of_forall fun E => .of_forall fun _ _ _ => ?_
    rw [ofFn_apply]
    split
    · exact E.one_mem
    · exact E.zero_mem
  add h h' := by
    refine ⟨tame_admission.add h.toTame h'.toTame, ?_⟩
    filter_upwards [h.fixed, h'.fixed] with E hE hE'
    filter_upwards [hE, hE'] with i hi hi' y x
    exact E.add_mem (hi ..) (hi' ..)
  neg h := by
    refine ⟨tame_admission.neg h.toTame, ?_⟩
    filter_upwards [h.fixed] with E hE
    filter_upwards [hE] with i hi y x
    exact E.neg_mem (hi ..)
  transpose h := by
    refine ⟨tame_admission.transpose h.toTame, ?_⟩
    filter_upwards [h.fixed] with E hE
    filter_upwards [hE] with i hi x y
    exact hi y x
  seq h h' := by
    refine ⟨tame_admission.seq h.toTame h'.toTame, ?_⟩
    filter_upwards [h.fixed, h'.fixed] with E hE hE'
    filter_upwards [hE, hE'] with i hi hi' y x
    rw [seq_apply, Matrix.mul_apply]
    exact sum_mem fun _ _ => E.mul_mem (hi' ..) (hi ..)
  tensor h h' := by
    refine ⟨tame_admission.tensor h.toTame h'.toTame, ?_⟩
    filter_upwards [h.fixed, h'.fixed] with E hE hE'
    filter_upwards [hE, hE'] with i hi hi' y x
    rw [tensor_apply]
    exact E.mul_mem (hi ..) (hi' ..)

end Mat

end OAI.NumberTheory.Langlands.OC
