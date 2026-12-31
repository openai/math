module

public import OAI.NumberTheory.Langlands.RS.Balance
public import OAI.NumberTheory.Langlands.RS.CuspGenericity.CuspGenericAPI
import OAI.NumberTheory.Langlands.RS.AutoFactorization
import OAI.NumberTheory.Langlands.AutoRealization.ArchPacket
import OAI.NumberTheory.Langlands.Adele.GlobalStdCharacter
import OAI.NumberTheory.Langlands.MGL.MirabolicClosure
import OAI.RepresentationTheory.Langlands.FlathClosure
import OAI.NumberTheory.Langlands.RegularClosure
import OAI.NumberTheory.Langlands.CuspClosure
import OAI.NumberTheory.Langlands.AutoClosure
import OAI.NumberTheory.Langlands.MGL.ArchClosure

/-! Closure: CuspGenericity. -/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

open MGL

variable (F : Type) [Field F] [NumberField F]

theorem haveCuspGenericity : CuspGenericity F := by
  have : LevelRegular F := haveLevelRegular F
  have : HaveMirabolic F := haveMirabolic F
  have : HasFlath := hasFlath
  have : HaveCuspRealization := haveCuspRealization
  have : AutoFactorization F := haveAutoFactorization F
  exact cuspGenericity (Adele.stdCharacter_isGlobal F)

theorem haveCuspPackets : CuspPackets F := by
  have : LevelRegular F := haveLevelRegular F
  have : HaveMirabolic F := haveMirabolic F
  have : CuspDecay := cuspDecay
  have : HasFlath := hasFlath
  have : HaveCuspRealization := haveCuspRealization
  refine buildPackets (haveUniquePacket F) ?_
  have : HaveAutoGrowth := haveAutoGrowth
  have : HaveArchDecay F := haveArchDecay F
  intro n _ π r x ψ hψ
  exact r.good_whittaker π.base.unitary hψ x

end OAI.NumberTheory.Langlands.RS
