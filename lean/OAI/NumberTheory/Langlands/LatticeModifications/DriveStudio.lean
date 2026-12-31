module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Acoustic.DriveSpot
public import OAI.NumberTheory.Langlands.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.Ignite
import OAI.NumberTheory.Langlands.LatticeModifications.Roll.LiveRide.LivePush
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.StudioFactor
import OAI.NumberTheory.Langlands.LatticeModifications.Test.CameraPrint
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Matinee

/-! # A muse in the studio -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG Calibration

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj
attribute [local irreducible] Play.post
set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {L : Lab ι} {U : Studio ι} {b : ℕ}
    {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]

namespace Studio

structure Muse (k : U.seed.Carriage N) where
  Y : Mint U.heart
  t : Play Y.metal.C N
  good : Y.Good 1
  coherent : t.Coherent
  ride : U.roll.LiveRide k Y.rise t.action
  factor (a) : Y.metal.price.Factor Y.metal.price (fun x => t.action x a) (len N a)
  cloud : ∃ m : Mist, m.Cloudy t.obj
  lit : Calibration.Lit t.action Y.metal.price

variable {k : U.seed.Carriage N}

lemma muse {H : Heart} {s : ActionA H.C N} {f : AF U.heart.C H.C}
    {Y : Mint H} {t} (g : Y.Glows s t)
    (a : f.Scales 1) (r : U.roll.LiveRide k f s) :
    Nonempty (Muse k) :=
  ⟨⟨Y.withView f,t,g.good.withView a,g.coherent,r.post g.rises.some,
    g.factor,g.cloud,g.lit⟩⟩

namespace Muse

variable [CanvasLaw] (v : U.Valid L b) (m : Seal.Mode) (w : Muse k)

abbrev bill := (U.test.venue w.Y.metal.price (v.priced w.good).feasible).P.price
abbrev post := w.t.post U.test.T.bar
abbrev look (L : Lab ι) := acFunctor (U.look w.Y L m).h

include v

private lemma driver :
    Nonempty (k.Driver (((U.stage L).gen m).trace.post (w.look m L)) w.post.orch) := by
  obtain ⟨l⟩ := v.look_draws m w.good
  have h := Test.print_clear (w.t.posts _) v.rich.resolves fun a _ hx =>
    ⟨(w.factor a).high hx.1,(w.factor a).low hx.2⟩
  apply Orch.Camera.Match.lift (good := w.coherent.sound) _ h w.ride
  exact {
    live := v.tail
    ok := fun x p a =>
      Metal.ok.iso (w.Y.lift _).2 ((l.vertex x).iso p a)
    via := fun x p a => acIso ((l.vertex x).iso p a)
    ray := fun f => ⟨f,fun x hp hq => (l.vertex x).naturality f hp hq⟩
    seat := fun e p hx hy => l.naturality e p hx hy }

lemma bills_clear : L.Clear m (w.bill v) := by
  intro z hz
  exact m.complete ((v.priced w.good).complete (v.inside hz))


lemma post_factor (a) {z} (hz : z ∈ L.tube) :
    (w.bill v z).Factor (w.bill v z) (w.post.obj a).ob (len N a) := by
  rw [post,Play.post_obj]
  exact v.post_factor w.good.metal hz (w.factor a)

lemma access (a) : L.Access (w.bill v) (w.bill v) (w.post.obj a) := by
  obtain ⟨_,hz⟩ := Scene.tube_nonempty L
  have h := w.post_factor v a hz
  rcases h.nonneg.eq_or_lt with e|l
  · rw [← e] at h
    exact .inr (Price.Factor.zero.mp h)
  · exact .inl ⟨_,fun _ k => (w.post_factor v a k).mk_shows l⟩

end Muse
end Studio

structure Scene.Emcee (A : Scene L) (m : Seal.Mode) (k : A.seed.Carriage N)
    (e : Performance (A.sec m).C N) : Prop where
  rides : k.Rides (A.gen m).trace e.action
  lit {z} : z ∈ L.tube → Calibration.Lit e.action ((A.sec m).P.price z)
  factor (a) {z} : z ∈ L.tube →
    ((A.sec m).P.price z).Factor ((A.sec m).P.price z) (fun x => e.action x a) (len N a)

namespace Studio

lemma Muse.emcee [CanvasLaw] [TensorMeasured N] [PanelLitAPI N] [Law.Calc]
    {m : Seal.Mode} {k : U.seed.Carriage N} (v : U.Valid L b)
    (h : (U.stage L).Acoustic m) (w : Muse k) : ∃ e, (U.stage L).Emcee m k e := by
  obtain ⟨d⟩ := w.driver v m
  have p := v.look m w.good
  obtain ⟨e,r,s⟩ := h.drive (w.bills_clear v m) p.shows (w.access v)
    (w.coherent.post _) d
  refine ⟨e,r,v.ignite w.good w.t w.lit w.cloud s,fun a _ hz => ?_⟩
  apply (w.post_factor v a hz).pull (DMap.shows_one.mp (p.shows hz))
  intro x
  let i := s.some.app x a
  exact ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
