module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbStrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step.ClimbLower
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Fits
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormShift

/-!
# Shifts and changes of bundle representative
-/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step

open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith} {A B C : R.Bundle} (v : Place R)

private theorem fits_of_form (i : IsoA A.gen B.gen) (h : A.form.reframe i = B.form) :
    A.Fits B i := by
  rw [Form.reframe_eq_iff,Bundle.integral_form,Bundle.integral_form] at h
  exact ⟨h.1,h.2⟩

public theorem fits_zero (B : R.Bundle) :
    (B.shift v 0).Fits B (IsoA.refl _) := by
  apply fits_of_form
  erw [Form.reframe_refl,← Bundle.shift_form,Form.shift_zero]

public theorem fits_add (B : R.Bundle) {s t u} (h : s+t=u) :
    ((B.shift v s).shift v t).Fits (B.shift v u) (IsoA.refl _) := by
  apply fits_of_form
  erw [Form.reframe_refl,← Bundle.shift_form,← Bundle.shift_form,
    ← Bundle.shift_form, Form.shift_shift,h]

public theorem fits_wr (B C : R.Bundle) (s) :
    ((B.shift v s).tensor C).Fits ((B.tensor C).shift v s) (IsoA.refl _) := by
  apply fits_of_form
  erw [Form.reframe_refl,← Bundle.tensor_form,← Bundle.shift_form,
    ← Bundle.shift_form,← Bundle.tensor_form,Form.shift_tensor]

public theorem fits_tensor (B C : R.Bundle) {s t u} (h : s+t=u) :
    ((B.shift v s).tensor (C.shift v t)).Fits ((B.tensor C).shift v u) (IsoA.refl _) := by
  apply fits_of_form
  erw [Form.reframe_refl,← Bundle.tensor_form,← Bundle.shift_form,← Bundle.shift_form,
    ← Bundle.shift_form,← Bundle.tensor_form,Form.shift_tensor_shift,h]

private theorem fit_r (A : R.Bundle) (s) :
    (A.tensor (v.lineBundle s)).Fits (A.shift v s) (tRUnit _) :=
  ⟨Bundle.integral_reframe_hom ..,Bundle.integral_reframe_inv ..⟩

variable {v} [SlopeKit R] [Serre.Available.{0}]
variable {f : Mor A.gen B.gen} (e : v.Eval)

public theorem post {i : IsoA B.gen C.gen} (h : B.Fits C i) {g} (k : f ≫ₐ i.hom = g) :
    (e.Strict A B f ↔ e.Strict A C g) ∧
    (e.Strict A B f → e.q A B f = e.q A C g) := by
  subst g
  have u := integral e h.hom
  have z := integral e h.inv
  refine ⟨⟨fun a => sseq a u, fun b => by simpa using sseq b z⟩,fun a => ?_⟩
  funext t
  refine le_antisymm ?_ (le_min_iff.mp (q_seq a u t)).1
  simpa using (le_min_iff.mp (q_seq (sseq a u) z t)).1

public theorem pre {i : IsoA C.gen A.gen} (h : C.Fits A i) {g} (k : i.hom ≫ₐ f = g) :
    (e.Strict A B f ↔ e.Strict C B g) ∧
    (e.Strict A B f → e.q A B f = e.q C B g) := by
  subst g
  have u := integral e h.hom
  have z := integral e h.inv
  refine ⟨⟨fun a => sseq u a, fun b => by simpa using sseq z b⟩,fun a => ?_⟩
  funext t
  refine le_antisymm ?_ (le_min_iff.mp (q_seq u a t)).2
  simpa using (le_min_iff.mp (q_seq z (sseq u a) t)).2


public theorem both_forward (hf : e.Strict A B f) (s) :
    e.Strict (A.shift v s) (B.shift v s) f ∧
    e.q (A.shift v s) (B.shift v s) f = e.q A B f := by
  have one : (v.lineBundle s).rank = 1 := R.rank_unit
  have j := (swr_iff e hf.rat (one.symm ▸ one_pos)).mpr hf
  have p := post e (fit_r v B s) (A := A.tensor (v.lineBundle s)) (tRUnit_nat f)
  have r := pre e (fit_r v A s) (A := A.shift v s) (f := f) (B := B.shift v s) rfl
  have k := r.1.mpr (p.1.mp j)
  refine ⟨k,(r.2 k).trans (((p.2 j).symm).trans ?_)⟩
  funext t
  erw [q_wr e hf.rat,one,mul_one]


private theorem twice (hf : e.Strict (A.shift v 0) (B.shift v 0) f) : e.Strict A B f := by
  apply (pre e (fits_zero v A) (Mor.aid_seq f)).1.mpr
  exact (post e (fits_zero v B) (A := A.shift v 0) (Mor.seq_aid f)).1.mp hf

public theorem both (s) : e.Strict (A.shift v s) (B.shift v s) f ↔ e.Strict A B f := by
  refine ⟨fun h => twice e ?_, fun h => (both_forward e h s).1⟩
  apply (pre e (fits_add v A (add_neg_cancel s)) (B := B.shift v 0) (Mor.aid_seq f)).1.mpr
  exact (post e (fits_add v B (add_neg_cancel s)) (Mor.seq_aid _)).1.mp (both_forward e h _).1

public theorem source_swap (s) : e.Strict (A.shift v s) B f ↔ e.Strict A (B.shift v (-s)) f := by
  refine Iff.trans ?_ (both e s)
  exact ((post e (fits_zero v B) (A := A.shift v s) (Mor.seq_aid f)).1.symm.trans
    (post e (fits_add v B (neg_add_cancel s)) (Mor.seq_aid _)).1.symm)

end OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Step
