module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Meter
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.ModeAlg.CovDefs
public import OAI.NumberTheory.Langlands.TensorMeasured

/-!
# Positive cores of metered machines

`Green`: a spread subsystem with
positive definite charge matrix. The basic meter formula for such
systems predicts strictly positive rank, equal to a determinant up to
known factors. Given such a core, systems over it have matrices
relative to its covariance. All in shifted coordinates.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
open Matrix

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}

namespace Meter

variable (L : Meter M P) {A : Shape}

def tags (c : Loom P A) := fun i => L.spread (c.lab i).stamp

def AllSpread (c : Loom P A) := ∀ i, L.tags c i = true

def Individual (c : Loom P A) :=
  (∀ i, L.tags c i = false) ∧ (∀ i, L.Static (c.lab i).stamp)

structure Green (m : Machine P) : Prop where
  spread : L.AllSpread m.pins
  pd : M.BasePD (L.queries m.pins)

def cov (m : Machine P) := M.fullCov (L.queries m.pins)

def sheetOver (c : Loom P A) (X : M.Sq A.pos) : M.Sq c.pos :=
  L.diag c - (L.queries c)ᴴ * X * L.queries c

end Meter

variable [Tensor N] [Abel N] [Measured N]

def Scene.total (S : Scene P) (m : Machine P) : ℝ := rk (S.rel m)

namespace Meter

variable (L : Meter M P) (S : Scene P)

def defect (m : Machine P) (c : Loom P m.A) (u : c.pos → Portion M) :=
  rk (S.link m c ⊓ (m.amb ◁ₐ (L.batch c u).map).pull ⊥)

end Meter
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

