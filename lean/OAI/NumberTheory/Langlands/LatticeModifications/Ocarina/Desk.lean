module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Viewport
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterWind
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Relay

/-! # A desk for listening in amber -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina

open PIT Supply

variable {I D ι : Type} [Serre.Available.{0}] {M : Machine I}

structure Desk (s : Station I) (h : Heading D ι) (r : Reader M D)
    (o : Office M D) where
  full (i) : (o.lamp i).Full
  mic : Monitor (o.screen s) r (o.lease s) (Valuable s h)
  listen : AF r.heart.C (amber s.U o.ink).C
  scale : listen.Scales 1
  factor : AI mic.af (listen.seq (light s.U o.ink))

namespace Desk

variable [AddCommGroup D] {o : Office M D} {e : Edict M D ι}

def listenAmber (h : o.Laws e) :
    Desk e.st e.head (o.reader e.st.U) o where
  full := h.full
  mic := o.monitor _ (fun x => h.rules x)
  listen := AF.id _
  scale := AF.scales_id _
  factor := AI.refl _

def listenGlass (h : o.Laws e) (g : o.ClearGlass)
    (f : ∀ {p}, Valuable e.st e.head p → o.FullWindow e.st p) :
    Desk e.st e.head (o.toViewer.reader e.st.U) o where
  full := h.full
  mic := o.glassMonitor _ g (fun x => h.rules x) f
  listen := (Relay.id ..).step g.path (amberPath _)
  scale := Relay.step_scales _ _ _ Relay.id_scales
  factor := ((Relay.id ..).compare g.path (amberPath _)).symm

end Desk
end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina
