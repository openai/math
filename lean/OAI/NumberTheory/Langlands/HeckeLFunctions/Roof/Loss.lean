module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Domain
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDomain
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormDegree

/-! Pole object on bundle arrows. -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Roof

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {A B : R.Bundle} {f : Mor A.gen B.gen}

/-- Pole object. Use on rational arrows only. -/
abbrev loss (A B : R.Bundle) (f : Mor A.gen B.gen) :=
  (A.domain B f).quot

theorem map_loss (m : AddMap R S) (hf : A.Rat B f) :
    Nonempty (IsoA (loss (m.bundle A) (m.bundle B) (m.g.map f)) (m.c (loss A B f))) := by
  rw [loss, m.domain hf]
  exact ⟨(m.exactC.rightExact.quotComp_isIso _).iso⟩

theorem loss_exact (hf : A.Rat B f) :
    ShortExactA (A.src B f) (A.domain B f).proj := by
  rw [← Bundle.range_src]
  exact ⟨hf.src_monic, Mor.exact_range _, Sb.proj_epic _⟩

theorem pole_eq (hf : A.Rat B f) :
    (A.form.pole B.form f).toReal = R.deg (loss A B f) := by
  rw [← EReal.toReal_coe_ennreal, Form.coe_pole, Bundle.bip_form, Bundle.d_form, hf.d_graph,
    Bundle.deg_form, ← EReal.coe_sub, EReal.toReal_coe]
  rw [← R.deg_iso hf.domainIso, sub_eq_iff_eq_add, add_comm]
  exact R.deg_exact (loss_exact hf)

theorem map_pole (m : AddMap R S) (hf : A.Rat B f) (c : ℝ)
    (hd : ∀ X, S.deg (m.c X) = c * R.deg X) :
    ((m.bundle A).form.pole (m.bundle B).form (m.g.map f)).toReal =
      c * (A.form.pole B.form f).toReal := by
  obtain ⟨i⟩ := map_loss m hf
  rw [pole_eq (m.rat hf), pole_eq hf, S.deg_iso i, hd]

end OAI.NumberTheory.Langlands.HeckeLFunctions.Roof
