module

public import OAI.NumberTheory.Langlands.WD.Class.WDClassIndDefs
public import OAI.NumberTheory.Langlands.WDCentered
import OAI.NumberTheory.Langlands.CenteredOp
import OAI.NumberTheory.Langlands.WD.ClassUnram
import OAI.NumberTheory.Langlands.WD.WDClassInd

/-!
# Induction of strings, and twists
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k] [Group W] [TopologicalSpace W] [WeilDegree W]
  {W' : Type} [Group W'] [TopologicalSpace W'] [WeilDegree W']
  (D D' : WD k W) (E : WD k W')
  (f : W →* W') [f.range.FiniteIndex] (hf : Compatible f) (ho : IsOpenMap f)

theorem ind_ofZero (X : FRep k W) (hx : X.OpenKer) :
    (ofZero X hx).ind f hf ho = ofZero (X.ind f) (hx.ind f ho) := by
  refine ext_r rfl ?_
  rw [N_ind_eq_zero _ f hf ho rfl]
  rfl

theorem ind_tensor :
    ((D.ind f hf ho).tensor E).Iso ((D.tensor (E.comp f hf)).ind f hf ho) := by
  rw [← cl_eq_iff, cl_tensor, cl_ind, cl_ind, cl_tensor, cl_comp, Class.ind_mul]

theorem ind_string (X : FRep k W) (hx : X.OpenKer) (m : ℕ) :
    ((string X hx m).ind f hf ho).Iso
      (string (X.ind f) (hx.ind f ho) m) := by
  let B : WD k W' := string 1 FRep.openKer_one m
  have h := ind_tensor (ofZero X hx) B f hf ho
  unfold B at h
  rw [ind_ofZero, comp_string] at h
  refine ((string_eq_tensor X hx m).ind f hf ho).trans ?_
  refine Iso.trans ?_ (string_eq_tensor _ _ m).symm
  exact h.symm

theorem ind_centered (X : FRep ℂ W) (hx : X.OpenKer) (m : ℕ) :
    ((centered X hx m).ind f hf ho).Iso
      (centered (X.ind f) (hx.ind f ho) m) := by
  let B : WD ℂ W' := centered 1 FRep.openKer_one m
  have h := ind_tensor (ofZero X hx) B f hf ho
  unfold B at h
  rw [ind_ofZero, comp_centered] at h
  refine ((centered_eq_tensor X hx m).ind f hf ho).trans ?_
  refine Iso.trans ?_ (centered_eq_tensor _ _ m).symm
  exact h.symm

theorem unram_ind (a : kˣ) :
    ((D.ind f hf ho).unram a).Iso ((D.unram (a ^ hf.d)).ind f hf ho) := by
  have h := D.ind_tensor ((1 : WD k W').unram a) f hf ho
  rw [tensor_unram, comp_unram, comp_one, tensor_unram] at h
  exact ((tensor_one _).symm.unram _).trans
    (h.trans (((tensor_one _).unram _).ind f hf ho))

theorem Class.unram_ind (x : Class k W) (a : kˣ) :
    (x.ind f hf ho).unram a = (x.unram (a ^ hf.d)).ind f hf ho := by
  simpa using (x.out.unram_ind f hf ho a).cl

theorem tate_ind (a : ℤ) :
    ((D.ind f hf ho).tate a).Iso ((D.tate a).ind f hf ho) := by
  have h := D.ind_tensor ((1 : WD k W').tate a) f hf ho
  rw [tensor_tate, comp_tate, comp_one, tensor_tate] at h
  exact ((tensor_one _).symm.tate _).trans
    (h.trans (((tensor_one _).tate _).ind f hf ho))

theorem Class.tate_ind (x : Class k W) (a : ℤ) :
    (x.ind f hf ho).tate a = (x.tate a).ind f hf ho := by
  simpa using (x.out.tate_ind f hf ho a).cl

variable (D : WD ℂ W) in
theorem twist_ind (a : ℂ) :
    ((D.ind f hf ho).twist a).Iso ((D.twist a).ind f hf ho) := by
  have h := D.ind_tensor ((1 : WD ℂ W').twist a) f hf ho
  rw [tensor_twist, comp_twist, comp_one, tensor_twist] at h
  exact ((tensor_one _).symm.twist _).trans
    (h.trans (((tensor_one _).twist _).ind f hf ho))

end OAI.NumberTheory.Langlands.WD
