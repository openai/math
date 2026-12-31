module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mint.Reseal
public import OAI.NumberTheory.Langlands.DG.Records.AcousticLift
public import OAI.NumberTheory.Langlands.DG.Graph.Ride
public import OAI.NumberTheory.Langlands.LatticeModifications.StepBoost
import OAI.NumberTheory.Langlands.Price.Factor.FactorBasic

/-! # Lifting a whole play on the resealed mint -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Mint

open _root_.CategoryTheory DG
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {N : Ac.{0}} [Tensor N] {H : Heart}
    (Y : Mint H) (s : ActionA H.C N)

def car : Y.coinage.seed.Carriage N where
  sit x a := s x a
  edge e a := s.map e (aid a)
  push x _ _ f := s.map (aid x) f

variable {Y s}

lemma ride {C : Ac.{0}} {F : AF H.C C} {t : ActionA C N} (m : s.ModData t F) :
    (Y.car s).Rides ⟨F,fun e => F.map e⟩ t :=
  ⟨m.move,fun _ _ => m.natural _ _,fun x _ _ f => by
    have h := m.natural (aid x) f
    rw [F.map_aid] at h
    exact h⟩

namespace Good
variable [SealLaw] (y : Y.Good 1)

lemma record {C : DGCat.{0}} [Stable C] {P : Enh Y.remelt.C C → Prop}
    (a : Audible Y.openHeart P) :
    Records y.reborn.rise P where
  inj := a.ext
  surj f g t := a.lift f g ⟨t.app,fun e => t.natural e⟩

variable {w : N → ℝ} {p : Performance Y.metal.C N}
    (b : Y.Boost s w p)

include y
omit [SealLaw] in
lemma clear : pad.Clear .full Y.coinage.house.P.price :=
  fun _ _ => Seal.Mode.complete _ y.metal.complete

include b

lemma rides :
    (Y.car s).Rides (Y.openHeart.post Y.emit.h).trace p.action := by
  have : (Y.car s).Rides Y.coinage.eval.trace p.action := ride b.up.some
  exact this.rep y.glimpse

omit y [SealLaw] in
lemma granted (a) :
    pad.Access Y.coinage.house.P.price Y.coinage.house.P.price (p.actor a) := by
  have h : Y.metal.price.Factor Y.metal.price (p.actor a).ob (w a) := b.factor a
  rcases h.nonneg.eq_or_lt with g|g
  · rw [← g] at h
    exact Or.inr (Price.Factor.zero.mp h)
  · exact Or.inl ⟨_,fun _ _ => h.mk_shows g⟩

lemma grant (a) : ∃ F : Enh Y.remelt.C Y.remelt.C, Y.coinage.Inner .full F ∧
    Nonempty (y.reborn.rise.Link y.reborn.rise (s.right a) (acFunctor F.h)) := by
  obtain ⟨g,e,-⟩ := y.rides b
  have run := (y.ready.see .full).runs
  let r : Y.coinage.seed.Rep Y.remelt.C.Obj :=
    ⟨fun x => Y.openHeart.obj (s x a),fun f => Y.openHeart.map (s.map f (aid a))⟩
  obtain ⟨F,k,⟨j⟩⟩ := y.ready.inner y.clear run
    ((Lab.Access.shows run).comp (granted b a))
    (g:=r)
    (Graph.Rep.isoMk (fun x => (g x a).untri) (by
      intro x z f
      dsimp only [Graph.Rep.post]
      rw [DGCat.Obj.comp_h_map]
      have h := e f a
      rw [p.actor_map] at h
      exact h))
  exact ⟨F,k,⟨⟨⟨fun x => acIso (Graph.Rep.isoAt j x),fun f => j.hom.naturality f⟩⟩⟩⟩

lemma rising (c : s.Coherent) :
    ∃ t : Play Y.remelt.C N, t.Coherent ∧ Nonempty (s.ModData t.action y.reborn.rise) ∧
      ∀ a, Y.coinage.Inner .full (t.obj a) :=
  (y.record (y.acoustic.audible (y.ready.clear .full))).play (Lab.Access.id _)
    (fun h g => h.comp g) c (y.grant b)

end Good
end OAI.NumberTheory.Langlands.LatticeModifications.Mint
