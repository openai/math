module

public import OAI.NumberTheory.Langlands.LatticeModifications.CostumeCore
public import OAI.NumberTheory.Langlands.TFun.TIso
public import OAI.NumberTheory.Langlands.Junction

/-!
# Winds between costumes

The actors are realized along spines. A wind gives an active embedding,
over maps of spines respecting the common global wires, from one actor-eye
to a stepped family of others.

Also some tests on the wind:
* Compatibility with stores, especially the empty support.
* Compatibility with chart kernels.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Costume

open Filter Supply
open scoped Ac

variable {K : Ac.{0}} [Tensor K]
  {E : Costumer K} {S : Script}

structure Spine (x : Costume E S) where
  C : Ac.{0}
  [tensor : Tensor C]
  inc : TFun C x.B.N
  bij : Function.Bijective inc.toAF.obj
  core : TFun K C
  through : TI (core.seq inc) x.wire

attribute [instance] Spine.tensor

namespace Spine

variable {x : Costume E S} (s : x.Spine) (v : x.View)

abbrev port := (x.a.port v).pull s.inc
abbrev sys := (s.port v).sys

/-- Realization on a spine of possibly fewer wires. -/
abbrev seen {D : Ac.{0}} [Tensor D] (z : TFun D s.C) :=
  (x.a.port v).pull (z.seq s.inc)

variable {I : Type} {T : Theme I} {y : Yearly E T}
  (t : ∀ i, (y i).Spine) (w : ∀ i, (y i).View)

structure Wind where
  z : ∀ i, TFun s.C (t i).C
  square (i) : TI (s.core.seq (z i)) (t i).core
  blow : (s.sys v).Junction (fun i => ((t i).seen (w i) (z i)).sys)

variable {s v t w}

namespace Wind

variable (h : s.Wind v t w) (U : UFrame I)

abbrev along (i) := (h.z i).seq (t i).inc
abbrev sees (i) := (t i).seen (w i) (h.z i)

abbrev Valid := h.blow.Valid U

/-- A support can be respected on representatives. -/
def Guards (r : x.B.S.Region) (d : ∀ i, (y i).B.S.Region) : Prop :=
  ∀ X (p : Sb ((x.eye v).eval (s.inc X))), (x.a.ctrl v).Supports r p →
    ∃ q : ∀ i, Sb (((y i).eye (w i)).eval (h.along i X)),
      h.blow.rel ((s.port v).tag p) (fun i => (h.sees i).tag (q i)) ∧
      ∀ᶠ i in U.f, ((y i).a.ctrl (w i)).Supports (d i) (q i)

abbrev Loyal := h.Guards U ⊥ (fun _ => ⊥)
abbrev Seeds := h.Guards U x.seed (fun i => (y i).seed)

def align (i) : TI (s.core.seq (h.along i)) (y i).wire :=
  ((TFun.TIso.assoc ..).symm.trans ((h.square i).post _)).trans (t i).through

/-- Viewing cuts on global wires. -/
def Tracks (X : K) (p : Sb ((x.eye v).eval (x.wire X)))
    (q : ∀ i, Sb (((y i).eye (w i)).eval ((y i).wire X))) : Prop :=
  h.blow.rel ((s.port v).tag (((x.eye v).eval.map (s.through.app X).hom).pull p))
    (fun i => (h.sees i).tag ((((y i).eye (w i)).eval.map ((h.align i).app X).hom).pull (q i)))

/-- Reading the kernels. Here the target voyage records are set to use the
source inventory. -/
def Reads (a : S.Record) (b : T.Records) : Prop :=
  ∀ X : Badges, X ⊆ a.tray.badges →
    h.Tracks _ (((x.eye v).eval.map ((x.chart a).π X)).ker)
      (fun i => ((((y i).eye (w i)).eval.map
        (((y i).chart {(b i) with tray := a.tray}).π X)).ker))

end Wind
end Spine
end OAI.NumberTheory.Langlands.LatticeModifications.Costume
