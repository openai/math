module

public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootRecord
public import OAI.NumberTheory.Langlands.LatticeModifications.Costume.Spine.Wind
public import OAI.NumberTheory.Langlands.LatticeModifications.TreeRootCable

/-!
# Touring permits

A tour couples an active wind and an arithmetic reel. The permitting
condition is compatibility on preparations: ordinary chart kernels
must specialize through the wind; likewise their signed fingerprints.

In particular, in applications to heated posts the same wind compares
all the costs of capsule III records on old preparations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Filter Supply Dust
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script}

/-- Obstruction on an ambient column: class modulo signed solutions. -/
def Dust.Chart.cob {N : Ac.{0}} [Tensor N]
    {m : Mill K Badge} {G : TFun K N} (g : Chart m G)
    (c : Cell Badge) : Mor (G (m.cell c).col) (g.mill.cell c).col :=
  (g.col c).down ≫ₐ (aid _ - g.weave.retract c ≫ₐ g.weave.inc c)

namespace Costume

variable {I : Type} {T : Theme I}
  (x : Costume E S) (v : x.View) (y : Yearly E T) (w : ∀ i, (y i).View)

structure Tour where
  s : x.Spine
  t : ∀ i, (y i).Spine
  wind : s.Wind v t w
  reel : S.Reel T

/-- Signed fingerprint. -/
def blot (a : S.Record) (c : Cell Badge) :=
  ((x.eye v).eval.map ((x.chart a).cob c)).ker


variable {x v y w}

def Spine.Wind.Signs {s : x.Spine} {t : ∀ i, (y i).Spine}
    (h : s.Wind v t w) (a : S.Record) (b : T.Records) : Prop :=
  ∀ c : Cell Badge, c.Fits a.tray.badges →
    h.Tracks _ (x.blot v a c) (fun i => (y i).blot (w i) {b i with tray := a.tray} c)

namespace Tour

variable (g : x.Tour v y w) (U : UFrame I)

structure Admits (a : S.Record) (b : T.Records) : Prop where
  sound : a.Sound
  reaches : ∀ᶠ i in U.f, (b i).Sound ∧ a.tray = (b i).tray
  runs : g.reel.On a.tray.sigils a.plan b.plan

structure Permit : Prop where
  valid : g.wind.Valid U
  loyal : g.wind.Loyal U
  seeds : g.wind.Seeds U
  works : g.reel.Works U
  reads {a b} : g.Admits U a b → g.wind.Reads a b
  signs {a b} : g.Admits U a b → g.wind.Signs a b

end Tour
end Costume
end OAI.NumberTheory.Langlands.LatticeModifications
