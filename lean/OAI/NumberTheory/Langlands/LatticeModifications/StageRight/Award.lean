module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Look
public import OAI.NumberTheory.Langlands.Calibration.PanelLitAPI.PanelAPI
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Strobe
import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Wave
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Metal
import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Dynamics
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.Ignite
import OAI.NumberTheory.Langlands.Calibration.LitInteger
import OAI.NumberTheory.Langlands.Subplay
import OAI.NumberTheory.Langlands.StockWave
import OAI.NumberTheory.Langlands.DG.Db.DbPlay
import OAI.NumberTheory.Langlands.H0Move
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Gauge.Good.Ready
import OAI.NumberTheory.Langlands.Cuts.LayerCut

/-! # Local proof obligation at a stock -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open Calibration DG

def Panels : Prop :=
  ∀ {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B] [AllLengths B],
    Law.JoinPrinciple B → PanelLitAPI B ∧ LocalAPI B

section

set_option backward.isDefEq.lazyProjDelta false

variable [Db.Law]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}

private lemma keys (z : W.A.Zoom (len A)) (t : (ink W).Tails) : Nonempty (Key z) := by
  obtain ⟨p,k⟩ := Db.backs z.coherent z.scales
  let e := p.performance k.coherent.sound
  have a : e.action = p.action := p.orch_action _
  have h : Nonempty (p.action.ModData z.act (ink W).H0) := by
    rw [← a]
    apply t.moveH0 (w := len A)
    · rw [a]
      exact k.factor
    · rw [a]
      exact k.through
  exact ⟨⟨p,k.coherent,k.factor,k.through,h.some⟩⟩

variable [CanvasLaw] [Law.Calc] [Law.PortCriterion]
    [DirectedStore S] [W.Sound]
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}

local notation "V" => Scene.sec (U.stage L) m

section

variable
    {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    [AllLengths B] [PanelLitAPI B] [LocalAPI B]
    {z : W.A.Zoom (len A)} {k : Key z} {r : Rig W j} {s : r.Start L m}

attribute [local irreducible] Play.post Play.subplay

private lemma kindle (scale : W.F.Scales 1)
    (P : Player s k) {b} (valid : U.Valid L b) (g : (r.gauge L m).ink.Good 1)
    (v : TFun B A) (w : ∀ x, len A (v x) = len B x) (rote : W.A.Rote v)
    {u} (hu : u ∈ L.tube) :
    Lit (P.act.restrict v) ((V).P.price u) := by
  have c := W.cloudy z scale _ k.fromHeart.some
  have c' : S.haze.Cloudy (k.metal.subplay v).obj := by
    intro x y t
    unfold Play.subplay
    exact c (v x) (v y) ((w x).trans (t.trans (w y).symm))
  have m₁ : k.metal.action.Slide z.act (ink W).H0 :=
    ⟨⟨k.lower.move,k.lower.natural⟩⟩
  have m₂ : P.act.Slide (k.posted U.test).action (acFunctor (r.gauge L m).look.h) :=
    ⟨⟨P.compare.move,P.compare.natural⟩⟩
  exact valid.ignite g _ (lit_integer (S.haze.regular_play _ c') s.tails.zeroth
    (m₁.sub_like v (k.metal.subplay_bi v) (.refl _)) (rote.real z W.essSurj))
    ⟨_,c'⟩ (m₂.sub_like v (.refl _) (k.metal.subpost_bi _ _)) hu

end

private lemma completeAct (p : Panels) (scale : W.F.Scales 1)
    {c : Load W j} {f : Floor W}
    (e : Enough c L m) (s : c.rig.Start L m) (k : Key f.zoom) :
    ∃ P : Player s k, P.Act := by
  obtain ⟨P,d⟩ := e.build s k
  have a := d.anchors
  obtain ⟨_,v⟩ := e.valid
  have r : (V).Revel (len A) P.showpiece :=
    ⟨fun _ _ h => e.factor s k P h _,
      a.wave v.tail e.rs e.acoustic e.good d.inner e.deep⟩
  exact ⟨P, {
    toAnchors := a
    discrete x u y w := by
      obtain ⟨z,hz,p,g,h⟩ := e.acoustic.narrow x y
      exact Cuts.noNeg _ ((r.factor u hz).high g) ((r.factor w hz).low h)
    attested := d.attested
    enhanced := Encore.coherent _ e.acoustic d.inner
    smaller t := Encore.coherent _ e.acoustic fun x => d.inner (t x)
    revel := r
    play u := a.tuned v.tail e.rs e.acoustic e.good d.inner u e.deep
    lit l t w rote := by
      obtain ⟨_,_⟩ := p l
      exact ⟨r.regular.smaller t w, fun _ => kindle scale P v (e.ink s) t w rote⟩
  }⟩

end

theorem award [CanvasLaw] [ZoomKit] [Law.Calc] [Law.PortCriterion] (p : Panels)
    [Db.Law] {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} [DirectedStore S] (W : Stock A S) [W.Sound] :
    W.F.Scales 1 → (Db.price W.C).Complete → Offers W := by
  intro scale complete
  have t : (ink W).Tails := (Box W).tails complete
  refine {
    spark := fun h _ _ l => spark (W.deep scale) h l
    zoom := W.zoom_dim scale
    key := fun z => keys z t
    thin := fun k => Windrow.metal _ _ k.factor
    tails := t
    go := ?_
  }
  intro _ _ _ _ L m _ r v rs g
  have h : (r.gauge L m).Good := ⟨t,g.scale⟩
  refine ⟨⟨h.ready v⟩,?_⟩
  obtain ⟨_,rfl⟩ := Load.covers r
  intro s z
  obtain ⟨_,rfl⟩ := Floor.covers z
  exact completeAct p scale ⟨⟨_,v⟩,rs,g,W.deep scale⟩ s

end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
