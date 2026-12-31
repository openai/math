module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Frost
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionBasic

/-!
# Stopping at an evaluation; realization
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac ENNReal

variable {R S : Arith} {v : Place R}

section
variable [R.TraceKit] (e : v.Eval) (t : ℝ)

lemma done_short {X Y Z : R.C} {f : Mor X Y} {g : Mor Y Z}
    (s : ShortExactA f g) (h : e.Done Y t) : e.Done X t ∧ e.Done Z t := by
  have b := (e.loss_short s).symm.le.trans (h.trans
    (ENNReal.ofReal_le_ofReal (e.trace_short s t)))
  rw [ENNReal.ofReal_add (e.trace_nonneg ..) (e.trace_nonneg ..)] at b
  exact ⟨(ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp
      ((add_le_add le_rfl (e.trace_le_loss ..)).trans b),
    (ENNReal.add_le_add_iff_left ENNReal.ofReal_ne_top).mp
      ((add_le_add (e.trace_le_loss ..) le_rfl).trans b)⟩
def cold : Frost R where
  mem X := e.Done X t
  epi {X Y f} s h := (done_short _ _ ⟨f.ker.incl_monic, f.exact_ker, s⟩ h).2
  mono {X Y f} s h := (done_short _ _ ⟨s, f.exact_range, f.range.proj_epic⟩ h).1
  nil {X} h := by
    apply le_antisymm _ (R.rk_nonneg _)
    by_contra! p
    let b := (e.trace X t + 1) / R.rk X
    have y := e.trace_nonneg X t
    have x : 0 ≤ b := div_nonneg (by linarith) p.le
    have u := (ENNReal.ofReal_le_ofReal_iff y).mp
      ((e.trace_le_loss X (b-0)).trans h)
    rw [e.trace_ker x,sub_zero,mul_div_cancel₀ _ p.ne'] at u
    linarith [e.len_nonneg (v.trans 0 b X).ker.obj]
lemma cold_pad {X} (h : (cold e t).mem X) (A : R.Bundle) :
    (cold e t).mem (A.obj ⊗ₒ X) := by
  change e.Done _ _
  unfold Place.Eval.Done
  rw [e.loss_tensor_bundle,e.trace_tensor_bundle,ENNReal.ofReal_mul (show 0 ≤ A.rank from (len _).nonneg A.gen)]
  exact mul_le_mul_right h _

end

namespace Frost

def pull (c : Frost R) (m : S.Map R) : Frost S where
  mem X := c.mem (m.c X)
  epi h := c.epi (m.exactC.map_epic h)
  mono h := c.mono (m.exactC.map_monic h)
  nil {X} h := (m.rank_eq _).symm.trans
    (((len _).iso (m.fiber.app X)).symm.trans (c.nil h))

lemma stops_pull (c : Frost R) (m : S.Map R) {X Y} (f : Mor X Y) :
    (c.pull m).Stops f ↔ c.Stops (m.c.map f) :=
  let q := m.exactC.map_exact f.exact_range
  let k := m.exactC.map_epic f.range.proj_epic
  ⟨stops_of_exact q k, fun h => h.quot k q.seq_eq_zero⟩

lemma Stops.tensor {c : Frost R} (pad : ∀ {X}, c.mem X →
    ∀ A : R.Bundle, c.mem (A.obj ⊗ₒ X)) {X Y} {f : Mor X Y}
    (h : c.Stops f) (A : R.Bundle) : c.Stops (A.obj ◁ₐ f) :=
  stops_of_exact ((R.exact_left _).map_exact f.exact_range)
    ((R.exact_left _).map_epic f.range.proj_epic) (pad h A)
lemma pull_pad {c : Frost R} (pad : ∀ {X}, c.mem X →
    ∀ A : R.Bundle, c.mem (A.obj ⊗ₒ X)) (m : S.Map R)
    {X} (h : (c.pull m).mem X) (A : S.Bundle) :
    (c.pull m).mem (A.obj ⊗ₒ X) :=
  c.epi (m.tc.mul _ _).hom_isIso.epic (pad h (m.bundle A))

end Frost
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
