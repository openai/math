module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.PackTree
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
public import OAI.NumberTheory.Langlands.ULPlan.SeqSub

/-!
# Lenses out of a categorical ultralimit
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle

open scoped Ac
open Filter Topology

variable {I : Type} (U : UFrame I)
variable (C : Ac.{0}) [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable (D : Ac.{0}) [Abel D] [Tensor D] [Measured D]

abbrev pathPlan (C : Ac.{0}) [Abel C] [Measured C] := U.ranked (fun _ => C)

/-- Exact tensor realization on bounded sequences, preserving lengths in the limit. -/
structure Hub where
  g : TFun (pathPlan U C).Seq D
  exact : g.toAF.Exact
  scale (X) : Tendsto (fun i => len C ((pathPlan U C).eval i X)) U.f (𝓝 (len D (g X)))

variable {U C D}
variable (h : Hub U C D)

/-- Witness for an object being the hub image of a given sequence. -/
structure Pivot (X : I → C) (Y : D) where
  ok : (pathPlan U C).ok X
  e : IsoA (h.g ((pathPlan U C).seqObj X ok)) Y

namespace Pivot

variable {h} {X X' : I → C} {Y Y' : D}
variable (p : Pivot h X Y) (q : Pivot h X' Y')

abbrev path := (pathPlan U C).seqObj X p.ok

def map (f : ∀ i, Mor (X i) (X' i)) : Mor Y Y' :=
  p.e.inv ≫ₐ h.g.map ((pathPlan U C).seqMor _ _ f) ≫ₐ q.e.hom

def cut (u : ∀ i, Sb (X i)) : Sb Y :=
  p.e.hom.push (h.g.sub ((pathPlan U C).seqSub _ u))

def ofIso (x : (pathPlan U C).Seq) (e : IsoA (h.g x) Y) :
    Pivot h (fun i => (pathPlan U C).eval i x) Y where
  ok := (pathPlan U C).ok_eval x
  e := e

def zero (h : Hub U C D) : Pivot h (fun _ => 0) 0 :=
  ofIso 0 h.g.zeroIso

def plus : Pivot h (fun i => bip (X i) (X' i)) (bip Y Y') :=
  ofIso (bip p.path q.path) ((h.g.bipIso ..).trans (bip.iso p.e q.e))

def tensor : Pivot h (fun i => X i ⊗ₒ X' i) (Y ⊗ₒ Y') :=
  ofIso (p.path ⊗ₒ q.path) ((h.g.mul ..).symm.trans (p.e.tensor q.e))

def col : (c : Col) → Pivot h (fun i => c.eval (X i)) (c.eval Y)
  | .zero => zero h
  | .one => p
  | .plus c d => (col c).plus (col d)

def word : (w : Tree) → Pivot h (fun i => w.eval (X i)) (w.eval Y)
  | .leaf => p
  | .pair w v => (word w).tensor (word v)

end Pivot

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
