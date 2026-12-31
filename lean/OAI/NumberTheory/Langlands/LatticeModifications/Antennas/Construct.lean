module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.MicLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.ConcertLaw.ConcertLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Grow
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.InclLeg.Brass
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Reeds
import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Recess

/-! # Concert law derivation -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight Filter Probe
open scoped Ac


def StepComplete : Prop :=
  ∀ {I : Type} [Serre.Available.{0}] (U : UFrame I), U.CI →
    ∀ H : I → Heart, LengthComplete (Heart.step U H).C

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I : Type} {S : Theme I} {x : Years K S} {U : UFrame I}
    {F : Face} {m : S.Records}

variable {p : x.Buttons} {t : ℕ → ℕ}

omit [Serre.Available] in
theorem grown_ci (g : x.Grown U p t F m) : U.CI :=
  ⟨_,g.choose_spec.decks.growing⟩

theorem StepComplete.base (w : StepComplete) (g : x.Grown U p t F m) :
    LengthComplete (Stand.coeff x U m).C :=
  w U (grown_ci g) (x.lot U F m).H

variable [MintLaw] [PricingAPI] [ScannerLaw] [PrismLaw] [Bare.Hand]
variable [MicLaw] [Gear.SaddleLaw] [Forge.DialLaw]

omit [Serre.Available] in
theorem concertLaw (w : StepComplete) : ConcertLaw where
  toLowerLaw := lowerLaw
  common h := commonDial h
  grow a h e := a.plays h e
    (MicLaw.current h.src).powered (MicLaw.current h.tgt).powered (w.base h.src)
  own a c g e := unison_music e (MicLaw.current g).powered (AF.scales_id _) (w.base g)
  horns.music := fun h l _ _ _ _ g g' e hk hc =>
    h.music l g' e hk hc (MicLaw.current g).powered (MicLaw.current g').powered (w.base g)
  pipes.music := fun h l _ z _ _ _ _ _ _ g g' e hk hk' hc =>
    h.music l z g g' e hk hk' hc (MicLaw.current g).powered (MicLaw.current g').powered (by
      have := grown_ci g
      apply w
      infer_instance)

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
