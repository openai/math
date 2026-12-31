module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Brace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetricTensor
import OAI.NumberTheory.Langlands.LMS.Basic

/-! Tensor and isomorphism compatibility of completed patch. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith

variable {R : Arith} {ι : Type} [Fintype ι] {p : ι → R.Place}
variable [LMS.CompletionTheory.{0}] [FormComplete R] {A B : Row R.B}

theorem Distinct.brace_act (hp : Distinct p) (e : A.Iso B) (z : ∀ i, (p i).system A) :
    brace p B (fun i => (p i).system.act e (z i)) =
      (brace p A z).reframe e.bdlGen := by
  refine (pts_dense p A).induction_on z ?_ (fun x => ?_)
  · exact isClosed_eq ((hp.brace_cont B).comp (continuous_pi (fun i =>
      ((p i).system.continuous_act e).comp (continuous_apply i))))
      ((Form.isometry_reframe _).continuous.comp (hp.brace_cont A))
  · simp_rw [Place.Lat.act_pt, hp.brace_pt]
    let Y := fun S => (A.bdl.patch p x S).reframe e.bdlGen
    refine B.bdl.patch_eq (Y := Y) hp.univ ?_ ?_ ?_
    · exact fun S i => (A.bdl.patch_edges p x S i).reframe _
    · dsimp only [Y]
      rw [Bundle.patch_empty]
      exact (R.reframe_gen_iso _).symm
    · intro i _
      dsimp only [Y]
      rw [Bundle.patch_singleton]
      rfl

theorem Distinct.brace_mul (hp : Distinct p) (z : ∀ i, (p i).system A)
    (w : ∀ i, (p i).system B) :
    brace p (A * B) (fun i => (p i).system.mul (z i) (w i)) =
      (brace p A z).tensor (brace p B w) := by
  suffices ∀ t : (∀ i, (p i).system A) × (∀ i, (p i).system B),
    brace p (A * B) (fun i => (p i).system.mul (t.1 i) (t.2 i)) =
      (brace p A t.1).tensor (brace p B t.2) from this (z, w)
  intro t
  refine ((pts_dense p A).prodMap (pts_dense p B)).induction_on t ?_ ?_
  · apply isClosed_eq
    · refine (hp.brace_cont (A * B)).comp (continuous_pi (fun i => ?_))
      exact ((p i).system.continuous_mul A B).comp (f := fun t :
        (∀ i, (p i).system A) × (∀ i, (p i).system B) => (t.1 i, t.2 i)) (by fun_prop)
    · exact Form.uniformContinuous_tensor.continuous.comp (((hp.brace_cont A).comp
        continuous_fst).prodMk ((hp.brace_cont B).comp continuous_snd))
  · rintro ⟨x, y⟩
    simp only [Prod.map_fst, Prod.map_snd, Place.Lat.mul_pt, hp.brace_pt]
    exact A.bdl.patch_tensor hp.univ B.bdl x y

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
