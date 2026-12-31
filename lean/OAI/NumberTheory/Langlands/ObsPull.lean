module

public import OAI.NumberTheory.Langlands.ObsBasic
public import OAI.NumberTheory.Langlands.PPLengthBasic

@[expose] public section

namespace OAI.NumberTheory.Langlands

universe u
variable {C D : Ac.{u}}

namespace SpMap

variable {S T : RawPP D}

/-- Restrict a specialization map along an additive functor. -/
def pull (a : SpMap S T) (F : AF C D) : SpMap (S.pull F) (T.pull F) where
  sp p := a.sp p
  sp_top := a.sp_top
  sp_bot := a.sp_bot
  inc f := a.inc (F.map f)

theorem pull_sp (a : SpMap S T) (F : AF C D) {X} (p : (S.pull F).pred X) :
    (a.pull F).sp p = a.sp p := rfl

end SpMap

namespace Obs

variable {G : Type} [AddCommGroup G] [Mul G] [PartialOrder G]
  {S T : RankPP D G}

/-- Restrict an observation along an additive functor. -/
def pull (a : Obs S T) (F : AF C D) : Obs (S.pull F) (T.pull F) where
  toSpMap := a.toSpMap.pull F
  scale := a.scale
  nonneg := a.nonneg
  len p := a.len p

theorem pull_sp (a : Obs S T) (F : AF C D) {X} (p : (S.pull F).pred X) :
    (a.pull F).sp p = a.sp p := rfl

@[simp] theorem pull_scale (a : Obs S T) (F : AF C D) : (a.pull F).scale = a.scale := rfl

end Obs
end OAI.NumberTheory.Langlands
