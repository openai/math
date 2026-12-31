module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vertical.Move.MoveEmb
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.StageGroup

/-!
# Dependence on level shifts only
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vertical

open ArithmeticIntersections Arith Tower TimeGroup _root_.MeasureTheory
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {I J : Type} [Finite I] [Finite J] {x : I} {y : J} {X Y : B.R.N}
    (m : Move T x y)

variable {L : T.Level}

theorem fix_stage {p : (T.prod I).pred X} :
    (T.stages (fun _ => L)).mem p ↔
      ∀ u, (∀ i, TimeGroup.map L.proj (u i) = 1) → T.act u p = p := by
  rw [← stagesAction_sub, ← (stagesAction_quotient _).fix_ker,
    WireSys.SubRightAct.mem_fix, and_iff_right (by trivial)]
  simp_rw [stagesFull_eval]
  exact forall_congr' (fun _ => imp_congr funext_iff Iff.rfl)

theorem level_action {p : (T.prod I).pred X}
    (hp : (T.stages (fun _ => L)).mem p)
    {u v} (h : ∀ i : I, TimeGroup.map L.proj (u i) = TimeGroup.map L.proj (v i)) :
    T.act u p = T.act v p := by
  have g := fix_stage.mp hp (u*v⁻¹) (fun i => by simp [h])
  conv_rhs => rw [← g, ← act_mul,mul_assoc,inv_mul_cancel,mul_one]

namespace Move

structure Like (n : Move T x y) (L : T.Level) : Prop where
  f : m.f = n.f
  shift (i) : TimeGroup.map L.proj (m.shift i) = TimeGroup.map L.proj (n.shift i)

namespace Like

variable {m} {n : Move T x y} (h : m.Like n L)
include h

theorem emb {p : (T.prod I).pred X} (hp : (T.stages (fun _ => L)).mem p) :
    m.emb p = n.emb p := by
  rw [emb_eq,emb_eq,level_action hp h.shift,h.f]

omit [B.R.NeutralTensor] [Finite I] [Finite J]

theorem factor : m.factor = n.factor := by
  have g := congrArg scale (h.shift x)
  exact g

theorem pat {p : Pattern T x} (hp : p.At L) : m.pat p = n.pat p := by
  have e : m.diag = n.diag :=
    Function.Embedding.ext (fun i => Subtype.ext (congrArg (fun f : I ↪ J => f i.val) h.f))
  ext j z
  by_cases hj : j ∈ Set.range m.diag
  · obtain ⟨i,rfl⟩ := hj
    rw [m.pat_diag,e,n.pat_diag,h.factor]
    congr 1
    exact hp _ _ _ (by simp [h.shift])
  rw [m.pat_off _ hj,n.pat_off _ (by rwa [← e])]

end Like
end Move
end OAI.NumberTheory.Langlands.FundamentalCurve.Vertical
