module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Brace
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Reel
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.BraceSpot
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.SpotReduce

/-! Patching is through a common over-bundle away from all patch places. -/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith
open scoped Ac

variable {R : Arith} {v : R.Place}

private theorem overlap (X Y S : R.Bundle) (e : IsoA X.gen Y.gen)
    (i : IsoA X.gen S.gen) (j : IsoA Y.gen S.gen) (comm : e.hom ≫ₐ j.hom = i.hom)
    (hi : Spot v (X.form.reframe i) S.form)
    (hj : Spot v (Y.form.reframe j) S.form) : Canopy v X Y e := by
  obtain ⟨f, hf⟩ := (X.integral_form S _).mp ((Form.reframe_le_iff ..).mp hi.1)
  obtain ⟨g, hg⟩ := (Y.integral_form S _).mp ((Form.reframe_le_iff ..).mp hj.1)
  refine ⟨S, f, g, ?_, ?_, ?_, hi.reduced i f hf, hj.reduced j g hg⟩
  · rw [hf]; exact i.hom_isIso
  · rw [hg]; exact j.hom_isIso
  · rw [hf, hg, comm]

theorem Distinct.brace_canopy {ι : Type} [Fintype ι] {p : ι → R.Place}
    (hp : Distinct p) (hv : ∀ i, v.Coprime (p i))
    [LMS.CompletionTheory.{0}] [FormComplete R] (A : Row R.B)
    (x : ∀ i, (p i).system A) :
    Canopy v A.bdl (brace p A x).rep (.refl _) := by
  refine overlap _ _ (brace p A (x ⊔ 0)).rep _ (.refl _) (.refl _) (Mor.aid_seq _) ?_ ?_
  · rw [Form.reframe_refl, Form.form_rep]
    have h := hp.brace_spot hv (le_sup_right (a := x) (b := 0))
    rwa [hp.brace_zero] at h
  · rw [Form.reframe_refl, Form.form_rep, Form.form_rep]
    exact hp.brace_spot hv le_sup_left

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
