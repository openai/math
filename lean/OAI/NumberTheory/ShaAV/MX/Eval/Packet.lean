module

public import OAI.NumberTheory.ShaAV.MX.Eval.Defs
public import OAI.NumberTheory.ShaAV.MX.Path.Curry
public import OAI.NumberTheory.ShaAV.MX.Path.Arc
public import OAI.NumberTheory.ShaAV.MX.Path.Inc
public import OAI.NumberTheory.ShaAV.NN.Basic
public import OAI.NumberTheory.ShaAV.Taylor.Index

/-!
# Packets and transfers

We expand near a center by adding an independent increment with `g`
parameters, the formal parameters downstairs, lifted upstairs via
the multiplication isogeny (see `inc`). In `packet` the center is
an ordinary point; in `pathPacket` the center may itself vary with
auxiliary probe variables. The coefficients through a given packet
weight give transfer matrices. All evaluations are normalized in the
same frame, determined by the hyperplane `b` downstairs.
-/

@[expose] public section
noncomputable section

namespace SAV.MX

variable [NNData] (X : AV) (b : X.ι → ℂ)
variable {σ : Type*} [Finite σ]

def packetPoint (l : ℕ) (x : X) : X.Arc (Fin X.g) :=
  X.lift x + X.param.inc l

def pathPoint (l : ℕ) (t : X.Arc σ) : X.Arc (σ ⊕ Fin X.g) :=
  t.rename Sum.inl + (X.param.inc l).rename Sum.inr

def packet (l J : ℕ) (x : X) (f : X → ℂ) : MvPowerSeries (Fin X.g) ℂ :=
  frameEval X b l J (packetPoint X l x) f

def pathPacket (l J : ℕ) (t : X.Arc σ) (f : X → ℂ) :
    MvPowerSeries (Fin X.g) (MvPowerSeries σ ℂ) :=
  MvPowerSeries.curry σ (Fin X.g) ℂ
    (frameEval X b l J (pathPoint X l t) f)

variable {ι κ : Type}

def staticEval (l J N : ℕ) (g : ι → X) (x : X) (f : κ → X → ℂ) :
    Matrix (ι × Taylor.idx X.wt N) κ ℂ :=
  Matrix.of fun i c =>
    MvPowerSeries.coeff i.2.val (packet X b l J (g i.1 + x) (f c))

def pathEval (l J N : ℕ) (g : ι → X) (x : X) (t : X.Arc σ) (f : κ → X → ℂ) :
    Matrix (ι × Taylor.idx X.wt N) κ (MvPowerSeries σ ℂ) :=
  Matrix.of fun i c =>
    MvPowerSeries.coeff i.2.val
      (pathPacket X b l J (X.lift (g i.1 + x) + t) (f c))

def atomEval (l m n N : ℕ) (g : ι → X) (x : X) :
    Matrix (ι × Taylor.idx X.wt N) (Atom X l m n) ℂ :=
  staticEval X b l (m + n) N g x (atom X l m n)

end SAV.MX
