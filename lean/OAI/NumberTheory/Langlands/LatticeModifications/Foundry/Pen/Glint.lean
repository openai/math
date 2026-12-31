module

public import OAI.NumberTheory.Langlands.LatticeModifications.Foundry.Pen.Charm
public import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Quotient
import OAI.NumberTheory.Langlands.LatticeModifications.Fabric.Dyed

/-!
# All base pages are charmed
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

open Supply Dust

variable {F : Type} [Field F] [NumberField F]
  {B : Backdrop} {S : FieldSetup F} {g : Foundry B S} {W : WireSys B.N}

open Fabric

namespace Foundry

namespace Pen

variable (P : g.Pen W) {r r' : (B.script S W).Record}

theorem on (h : r.Sound) : Ordinary.On (B.lib S) W r.tray.sigils r.plan :=
  (Ordinary.role_iff ..).mp h.on_tray

theorem base_charms (h : r.Sound) (A : Badges) :
    P.Charms (A.withZoom r.tray.badgeZoom) (r.plan _) ((P.piece r).base A) :=
  P.charms _ _ (fun hw => .inr (by rw [hw]; exact (on h).empty))

theorem core_eq (h : r.Sound) (A : Badges) :
    P.T.pre ((P.piece r).π A) ⊥ = P.e (g.raw W r A) :=
  (P.base_charms h A).ker

theorem base_paint (h : r.Sound) (A : Badges) :
    ∃ (X : B.N.op) (f : Mor X _), (g.glass.pages r.tray A).mem f ∧
      ArrowEq (((P.piece r).base A).up) (P.H.map f) :=
  (P.base_charms h A).paint

include P in
theorem raw_law (h : r.Sound) :
    PageLaw (g.mill r.tray).b W.op r.tray.badges (g.raw W r) :=
  haveI := P.independent
  pageLaw_dyed _ _ _ P.ready.library P.ready.ribbon _ r.tray.badgeZoom (on h)

theorem base_ok (h : r.Sound) : BaseOK (P.piece r) P.T r.tray.badges where
  split _ := (P.base_charms h _).split
  law := by
    have e : core (P.piece r) P.T = fun A => P.e (g.raw W r A) :=
      funext (P.core_eq h)
    rw [e]
    exact (P.raw_law h).emb P.e

end Pen

end Foundry

end OAI.NumberTheory.Langlands.LatticeModifications
