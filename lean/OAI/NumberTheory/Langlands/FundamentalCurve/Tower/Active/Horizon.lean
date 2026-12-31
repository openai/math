module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Active.Extension.Dynamic
public import OAI.NumberTheory.Langlands.WireSys.PullSub

/-!
# The whole active horizontal system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

namespace Active

variable (e : T.Active y) (A : T.Atlas) [A.Valid] {w : ℝ}

variable [e.Valid]

abbrev horizon := e.tower.unary.pull e.neutral

abbrev horizonAct : e.horizon.RightAct T.Z := e.tower.D.action.pull _

@[instance_reducible]
def sky : e.Extension e.horizon where
  emb := (castEmb (congrArg e.R.wireOver e.strong.neutral_seq)).comp <|
    embOverToEmb (e.tower.D.sub.incl.pull e.neutral).asOver
  extend := (e.neutralEmb.lift _ e.horizontal).toEmb
  comp := Emb.ext fun _ => rfl

theorem sky_dynamic [LevelSourceAPI] [e.tower.Valid] [SecondCountableTopology T.K] :
    e.sky.Dynamic e.horizonAct := by
  let L := Level.full (T := e.tower)
  constructor
  · intro X p
    exact (L.mem_iff_core _).mp (show L.D.sub.mem _ from p.property)
  · intro X p z
    exact (L.D.eval_incl z p).symm.trans (L.eval_eq_act z _)

end Active
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
