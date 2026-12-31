module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Halo
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Brace
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Patching charge per place. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
variable {R : Arith} [LMS.CompletionTheory.{0}]

/-- Compatibility of a halo with single-place degree changes. -/
structure Halo.Stitches {v : R.Place} (l : Halo v) : Prop where
  continuous (A : Row R.B) (u) : Continuous (l.value A u)
  patch (A : Row R.B) (u) (x : v.Lat A.bdl) :
    x.form.d u = A.bdl.form.d u + (l.value A u x.pt : EReal)

variable {ι : Type} [Fintype ι] {p : ι → R.Place} [FormComplete R]

theorem Distinct.stitch (hp : Distinct p) {l : ∀ i, Halo (p i)}
    (hl : ∀ i, (l i).Stitches)
    (A : Row R.B) (z : ∀ i, (p i).system A) (u : A.bdl.Cut) :
    (brace p A z).d u = A.bdl.d u + ((∑ i, (l i).value A u (z i) : ℝ) : EReal) := by
  rw [← Bundle.d_form A.bdl]
  exact hp.brace_d A z u _ (fun i => (hl i).continuous A u) (fun i => (hl i).patch A u)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
