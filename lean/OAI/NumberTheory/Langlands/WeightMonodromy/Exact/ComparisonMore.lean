module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Functor
public import OAI.NumberTheory.Langlands.WeightMonodromy.Mixed.MixedProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Mixed.MixedTensor
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.WDRes
import OAI.NumberTheory.Langlands.FRep.Char

/-!
# Properties for mixed models
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}
variable [GeoAPI]

omit [LocalWDData] [LocalWDTheory] in
private lemma geometric_ss (h : X.Geometric) : X.ss.Geometric :=
  h.tensorGenerated (Mixed.generated_ss .self)

lemma ss_char (v : FinPlace F) (h : X.Geometric) :
    (X.ss.wd v).r.char = (X.wd v).r.char := by
  induction X using ses_induction with
  | zero X hx =>
    exact ((geometric_ss h).wd_iso h (X.ss_iso.mpr (semisimple_of_dim_zero hx)) v).r.char
  | step X Y Z e s ih =>
    have gx := h.of_subquotient e.isSubquotient_left
    have gz := h.of_subquotient e.isSubquotient_right
    have iso : Y.ss.Iso (X.prod Z.ss) := e.ss.trans
      ((X.ss_iso.mpr s.semisimple).prod (.refl _))
    rw [((geometric_ss h).wd_iso (gx.prod (geometric_ss gz)) iso v).r.char,
      (gx.wd_prod (geometric_ss gz) v).r.char, (gx.wd_SES h gz e v).r.char]
    exact (char_prod _ _).trans (by rw [ih gz])

lemma extra : Mixed.Extra := by
  intro F _ _ p _ X h
  exact {
    ss_char := fun v => ss_char v h
    clear := fun _ hv => (h.wd_unramified hv).1
    tensor := tensor h
    res := fun f v w e => ⟨_, (h.wd_galRes f e).r.symm⟩
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
