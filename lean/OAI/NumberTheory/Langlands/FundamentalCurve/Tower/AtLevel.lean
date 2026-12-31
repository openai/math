module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.System

/-! # Level subsystem from a subgroup -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

variable {B : Base} [B.R.NeutralTensor] (T : Tower B)

def atLevel (H : Subgroup T.K) : T.D.sub.sys.Sub :=
  (T.D.action.comp (MonoidHom.inr _ _)).fix H

theorem mem_atLevel {H : Subgroup T.K} {X} {x : T.D.sub.sys.pred X} :
    (T.atLevel H).mem x ↔ ∀ g ∈ H, T.D.action.act (1, g) x = x :=
  Iff.rfl

theorem atLevel_anti : Antitone T.atLevel :=
  fun _ _ h _ _ hx g hg => hx g (h hg)

variable (H : Subgroup T.K) [n : H.Normal]

theorem atLevel_stable : T.D.action.Stable (T.atLevel H) := by
  intro z X p hp
  rw [mem_atLevel] at *
  intro g hg
  have hm := n.conj_mem g hg z.2
  have he : z * (1,g) = (1,z.2 * g * z.2⁻¹) * z := Prod.ext (by simp) (by simp)
  rw [← T.D.action.act_mul_app, he, T.D.action.act_mul_app, hp _ hm]

def atLevelAct : (T.atLevel H).sys.RightAct T.Z :=
  T.D.action.restrict (T.atLevel_stable H)

@[simp] theorem incl_atLevelAct (z) {X} (x : (T.atLevel H).sys.pred X) :
    (T.atLevel H).incl ((T.atLevelAct H).act z x) =
      T.D.action.act z ((T.atLevel H).incl x) :=
  rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
