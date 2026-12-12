module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Base
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Busemann

/-! W disk operations, shift and length. -/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

variable [Digit]

open OAI.NumberTheory.Transcendence.Schanuel.CAT MeasureTheory

variable (A : Arena) {X : Type}

theorem length_wCenter (u : C(Circle, A X)) :
    A.length (wCenter u) = ∫ z, A.length (u z) ∂circleMeasure := by
  let := A.alphabet (wCenter u)
  simp only [A.length_def, integral_neg]
  rw [Line.bus_wCenter _ (fun _ => A.parallel _)]

theorem shift_wCenter {u v : C(Circle, A X)}
    {t : Circle → ℝ} (ht : Continuous t) (hv : ∀ z, v z = A.shift (u z) (t z)) :
    wCenter v = A.shift (wCenter u) (∫ z, t z ∂circleMeasure) :=
  letI := A.alphabet (wCenter u)
  (A.anchorLine X).shift_wCenter (fun _ => A.parallel _) ht hv

theorem wMap_shift (t : ℝ) : WMap (fun x : A X => A.shift x t) where
  continuous := (A.isometry_shift t).continuous
  map u v h :=
    letI := A.alphabet (wCenter u)
    ((A.anchorLine X).wMap_shift A.parallel t).map u v h

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena
