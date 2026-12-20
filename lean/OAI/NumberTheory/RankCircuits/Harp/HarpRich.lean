/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Pitch
public import OAI.NumberTheory.RankCircuits.Harp.Whistle

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Archive

variable (z : Archive) [z.Ukulele]

/-- The Harp contract is fulfilled. -/
theorem richHarp : z.RichHarp where
  toPitchEngine := z.pitchEngine
  voucher := z.cache_erosion
  trace_leash := z.cache_leash

end OAI.NumberTheory.RankCircuits.Archive
