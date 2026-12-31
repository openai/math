module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal.Instrument
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormDomainTensor

/-!
# Tensoring compression bounds
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
@[expose] public section

open ArithmeticIntersections ED Pairing HeckeLFunctions Arith Spool
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Division] [Algebra K0 B.k]
variable {L : T.Level} {X Y Z : L.Spool}
variable {d e : Type} [Fintype d] [Fintype e]
variable {n : ℕ}

attribute [local instance low] InnerProductSpace.complexToReal


/-- Lattices varying within the compression bound. -/
def Tight (X : L.Spool) (u : Poses L n → Form X.gen) : Prop :=
  ∃ M, ∀ p, edist (u p) X.h.form ≤ ENNReal.ofReal (M * ratio p)

namespace Tight

omit [Division] [Algebra K0 B.k]

lemma base (X : L.Spool) : Tight (n := n) X (fun _ => X.h.form) :=
  ⟨0,fun _ => by simp⟩

variable {u : Poses L n → Form X.gen}

lemma bound (h : Tight X u) :
    ∃ M, 0 ≤ M ∧ ∀ p, edist (u p) X.h.form ≤
      ENNReal.ofReal M * ENNReal.ofReal (ratio p) := by
  obtain ⟨m,e⟩ := h
  refine ⟨max 0 m,le_max_left ..,fun p => (e p).trans ?_⟩
  have hp : 0 ≤ ratio p := Finset.sum_nonneg fun i _ => (p i).scale_pos.le
  rw [← ENNReal.ofReal_mul (le_max_left ..)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right ..) hp)


lemma tensor (h : Tight X u) {v} (k : Tight (n := n) Y v) :
    Tight (X.tensor Y) (fun p => (u p).tensor (v p)) := by
  obtain ⟨a,ha,h⟩ := h.bound
  obtain ⟨b,hb,k⟩ := k.bound
  have hx := L.H.rank_nonneg X.gen
  have hy := L.H.rank_nonneg Y.gen
  have ha := mul_nonneg hy ha
  have hb := mul_nonneg hx hb
  refine ⟨L.H.rank Y.gen * a + L.H.rank X.gen * b,fun p => ?_⟩
  rw [ENNReal.ofReal_mul (add_nonneg ha hb), ENNReal.ofReal_add ha hb, add_mul,
    ENNReal.ofReal_mul hx, ENNReal.ofReal_mul hy, mul_assoc, mul_assoc]
  rw [show (X.tensor Y).h.form = _ from (X.h.tensor_form Y.h).symm]
  refine (edist_triangle _ (X.h.form.tensor (v p)) _).trans (add_le_add ?_ ?_)
  · exact (Form.edist_tensor_right_le ..).trans (mul_le_mul_of_nonneg_left (h p) bot_le)
  · exact (Form.edist_tensor_left_le ..).trans (mul_le_mul_of_nonneg_left (k p) bot_le)

end Tight

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Literal
