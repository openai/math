module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.ExtensionsProof
public import OAI.NumberTheory.Transcendence.MixedTate.OneGeometric
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ConjJump
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ResReader
import OAI.NumberTheory.Transcendence.Groups.BotTwist

/-! # Deck assembly -/

public section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open MumfordTate Groups

theorem ArDeck.assemblyStep [ArchTateTheory] [ArithmeticData] [ArithmeticFactor]
    (hf : NOneFull) : ArDeck where
  res := res_hodgeGauge _
  full := hf

theorem PacketDeck.assemblyStep [ArDeck] [NoMix] [GaloisTheory] [FrickeTheory]
    [Rankin.LValues] [ArchTheorem] [GeometricGeneric] : PacketDeck where
  bot := GeometricGeneric.over bot_le
  geom := geometric_generic
  polar h hp := ⟨_,_,(h.comparison bot_le).polarizable hp⟩

theorem ZetaDeck.assemblyStep [PacketDeck] [ArchTheorem] [ConjJump] : ZetaDeck where
  const {_ _ _ V} h σ := (h.comparison bot_le).twists (V.jump_mem_group (.bot σ))
  real h := isRationalPoint_gl_iff.mp h.conjJump

end OAI.NumberTheory.Transcendence.MixedTate.Modular
