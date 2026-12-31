module

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.CipherClip
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.AlbumPlay
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Choir.AlbumNest
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.BareBasic

/-! # Bare sampler closure -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open PIT Lab Probe Supply

-- Control projection costs
set_option backward.isDefEq.lazyProjDelta false

def GlassReady : Prop :=
  ∀ {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
    {I L : Type} {U : UFrame I} {W : UFrame L}
    {H : L → Type} {Z : ∀ i, UFrame (H i)}
    {S : Theme I} {x : Years K S} {π : (W.bind Z).Reindex U} {p s F m},
    x.Choir π p s F m → Nonempty (Years.GlassTruss x π m)

variable [DayLaw] [ZenithLaw] [EdenLaw] [SealLaw] [CastLaw] [CanvasLaw]

theorem makeAlbum [Forge.DialLaw] [Bare.Hand] [Test.RFLaw] [PackLaw] [PileLaw]
    (glass : GlassReady) : AlbumLaw where
  ready c h := ⟨h.ready,h.bench c⟩
  archive c h :=
    { toRecorded := h.recorded (glass h).some c
      inStock := ⟨h.ci,inferInstance,h.rows.mono fun _ v =>
        ⟨(by change Finite ↥(_ : Face); infer_instance),v.bench c,
          (Route.enters_id _).toSafe,one_pos⟩⟩
      dense := h.dense c
      ice := h.denseIce c }
  echo c h := h.echo c

theorem makeRecord [AlbumLaw] [BookLaw] [Price.InitialAPI] [SplitLaw]
    (K : Ac.{0}) [Tensor K] [Serre.Available.{0}] (c) : RecordLaw K c where
  echo := AlbumLaw.echo c
  recorded h := (AlbumLaw.archive c h).toRecorded
  joint h := h.joint c
  scanRules := albumPlay
  nested := Years.Choir.nested c

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
