module

public import OAI.NumberTheory.Langlands.LatticeModifications.Skit
import OAI.NumberTheory.Langlands.LatticeModifications.FairFilm
import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Sealed
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KrillEarn
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spectrum.Spectrum
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.CloseWallet
import OAI.NumberTheory.Langlands.Probe.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CloseMint
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.PrismClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.TwilightClosure

namespace OAI.NumberTheory.Langlands.LatticeModifications

public theorem skitLaw : SkitLaw := by
  have : SkitSpectrum := by
    constructor
    intro _ _ _ _ _ _ _ _ _ _ h pad valid
    exact ⟨h.valid, h.reads pad valid, (h.verified pad valid).toChecks⟩
  constructor
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d h μ r δ B
    active accept valid apart
  have := PIT.krillLaw
  have := Tiny.kit
  have := Tiny.prism
  have := Tiny.twilight
  have := Peak.walletLaw
  have := haveMintLaw
  have := Rees.specialization
  have z : d.Cue h μ r δ B := ⟨active, accept, valid, apart⟩
  exact z.play fun coverage => Tiny.Twilight.crescent coverage z.wages accept.good.weak

end OAI.NumberTheory.Langlands.LatticeModifications
