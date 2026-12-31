module

public import OAI.NumberTheory.Langlands.Billboard
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.Ignite
public import OAI.NumberTheory.Langlands.Subplay
public import OAI.NumberTheory.Langlands.Calibration.LitInteger

/-! # Lit billboard -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt
open DG Calibration

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] [TensorMeasured B]
    [AllLengths B] [PanelLitAPI B] [LocalAPI B] [Law.Calc] [CanvasLaw]

attribute [local irreducible] Play.post Play.subplay

lemma Billboard.lit {q : F.Prompt L m A} {p e} (h : q.Billboard p e)
    {b} (v : F.studio.Valid L b) (c : ∃ f : Mist, f.Cloudy p.obj)
    (r : TFun B A) (w : ∀ x, len A (r x) = len B x)
    (a : (q.c.action.restrict r).IsRealizable)
    {z} (hz : z ∈ L.tube) :
    Calibration.Lit (e.action.restrict r) ((F.venue L m).P.price z) := by
  obtain ⟨_,n,-⟩ := h.plays
  have y : q.gauge.ink.Good 1 := q.ready.tails.toGood.withView n.liner.scale
  obtain ⟨f,k⟩ := c
  have k' : f.Cloudy (p.subplay r).obj := by
    intro x y t
    unfold Play.subplay
    exact k (r x) (r y) ((w x).trans (t.trans (w y).symm))
  have m₁ : p.action.Slide q.c.action q.Y.H0 :=
    h.H0.map fun o => ⟨o.move,o.natural⟩
  have m₂ : e.action.Slide (q.posting p).action (acFunctor q.gauge.look.h) :=
    h.look.map fun o => ⟨o.move,o.natural⟩
  exact v.ignite y _ (lit_integer (f.regular_play _ k') q.ready.tails.zeroth
    (m₁.sub_like r (p.subplay_bi r) (.refl _)) a)
    ⟨f,k'⟩ (m₂.sub_like r (.refl _) (p.subpost_bi _ _)) hz

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Folio.Prompt
