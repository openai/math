module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.HarborOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.NorthWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SignalFog
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SeaPatrol
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TapeSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Prismatic

/-!
# Open water modulo peer principle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I D ι : Type} {M : Machine I} {s : Station I}
    {p : Lamps M} {B : Kite.Provider M}

structure FairWind (s : Station I) (p : Lamps M) (B : Kite.Provider M) :
    Prop extends Aboard s p, NorthWind s p B

theorem Credit.float {Y} {g : Coins M Y} (h : Credit s g) :
    Floater s g where
  allowed := h.allowed
  mint := h.mint
  approaches := (Approaches.const s.F.supports_zero).congr (h.zero.mono fun _ t => t.symm)

namespace FairWind

variable (w : FairWind s p B)

include w

theorem vacant {Y} {g : Coins M Y} (h : Floater s g) : Vacant s p g :=
  w.toFoundation.vacant h.allowed h.approaches h.mint

theorem anchor : Anchor s p B :=
  ⟨w.toAdjusted,w.full,w.flies,fun _ h => w.vacant h.float⟩

theorem cover {Y} {g : Coins M Y} (v : Vacant s p g) (a : Allowed s.U s.K s.F Y)
    (sp : RoleSpare s.U Y) (u : Approaches s.U s.F (fun i => (Y i).width) 0)
    {x} {P : Plate p} (sq : Squeeze s x x P P) :
    Covered s x P g :=
  Patrol.covered (v.patrolAt _) w.toAboard a sp u sq

theorem protect {x} {P : Plate p} (sq : Squeeze s x x P P) : Protected s B x P :=
  ⟨w.toAboard.tight sq,w.lifts sq,fun _ h =>
    w.cover (w.anchor.clears _ h) h.allowed h.spare h.float.approaches sq⟩

variable [AddCommGroup D] {d : Duplex p D} {h : Heading D ι}

theorem outpost (r : d.Rates s h) (k : d.Strict s) : Outpost s d h B :=
  ⟨w.anchor,r,fun z c => w.protect (k _ _ z c)⟩

omit w in
theorem strict (r : d.Rates s h) (k : d.Stretch s) : d.Strict s :=
  fun _ _ z => (k _ _ z _ (r.white z) le_rfl).2

theorem ward (r : d.Rates s h) (k : d.Stretch s) : Ward s d h B where
  toAnchor := w.anchor
  rates := r
  protect := (w.outpost r (strict r k)).protect
  holds _ _ z _ a b := ⟨(k _ _ z _ a b).1,fun c => w.toAboard.tight ((k _ _ z _ a b).2 c)⟩

omit w in
theorem paidBlank {o : Office M D} (w : FairWind s o.lamp B)
    (r : o.duo.Rates s h) (k : o.duo.Strict s)
    {fee Y} (f : Pulse M Y) (a : FreePulse s fee Y)
    (v : Vacant s o.lamp (Pulse.coin f o.toViewer)) :
    (o.orders s s.Open h).Pulses s.U fee f :=
  (w.outpost r k).patrol a f (v.patrolAt _) fun z c =>
    (w.cover v a.lane.allowed a.lane.use.spare
      (a.blank.1 ▸ a.lane.extra.app) (k _ _ z c)).watches

end FairWind

/-- Peer principle needed in open water. -/
def PeerPrinciple :=
  ∀ {I D ι : Type} {M : Machine I} {s : Station I} {p : Lamps M}
    {B : Kite.Provider M} [AddCommGroup D] {d : Duplex p D} {h : Heading D ι},
    FairWind s p B → s.pad = 0 → h.Valid s.F → d.Rates s h → d.Strict s →
      Duplex.Peer s d h

theorem FairWind.sea (w : FairWind s p B) (r : Reckons s p) (k : PeerPrinciple) :
    OpenSea s p B where
  anchor := w.anchor
  vacant _ := w.vacant
  tight := w.toAboard.tight
  protectedCut := w.protect
  ward _ _ _ := w.ward
  paidBlank _ eq _ _ a b := by subst p; exact w.paidBlank a b
  basisApproval _ eq _ _ h := by
    subst p
    exact (w.ward h.toRates h.stretch).basis_week r h.sales
      (w.paidBlank h.toRates (strict h.toRates h.stretch))
  coversVacant _ a sp u v _ _ := w.cover v a sp u
  coversPatrol _ a sp u v _ _ := Patrol.covered v w.toAboard a sp u
  peer _ _ := k w
  glide := w.glide
  horizontal := w.horizontal

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
