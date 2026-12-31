module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Shadow

/-!
# Scalar cuts for any scalar sample
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {B : Base} [B.R.NeutralTensor]

omit [B.R.NeutralTensor] in
theorem scalar_selected (γ : ReturnGerm B.P) :
    γ.Selected B.P.scalarMotion.sample :=
  (B.P.scalarMotion.selected_sample γ).2 (Eventually.of_forall fun _ => trivial)

variable (hr : ReadsAll B) (s : Sample B.P Unit)
variable {A : B.R.N} {Y : (B.R.ofN A).Cut}
include hr

theorem ReadsAll.blind_family (h : Member B.D A Y) :
    s.IsCoreFamily (B.R.ofN A) (fun z => turn B.D A z Y) := by
  simp_rw [fun z => hr.scalar.turn z h]
  have hf := (hr.scalar.core.mp h).family
  refine ⟨hf.neutral, hf.visible, hf.continuous, hf.cheap, ?_⟩
  intro ε he
  obtain ⟨c,hc,h⟩ := hf.matching ε he
  refine ⟨c,hc,fun z γ _ {_} => ?_⟩
  have : γ.theta s = γ.theta B.P.scalarMotion.sample :=
    Prod.ext rfl (Subsingleton.elim ..)
  rw [this]
  exact h z γ (scalar_selected γ)

theorem ReadsAll.blind (h : Member B.D A Y) :
    s.Core (B.R.ofN A) Y :=
  ⟨_, hr.blind_family s h, h.one⟩

theorem ReadsAll.blind_turn {s : Sample B.P Unit} (hs : s.Action)
    (h : Member B.D A Y) (z : TimeGroup Unit) :
    turn B.D A z Y = s.act (B.R.ofN A) z Y := by
  simpa only [h.one] using hs.eq_act (hr.blind_family s h) z

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
