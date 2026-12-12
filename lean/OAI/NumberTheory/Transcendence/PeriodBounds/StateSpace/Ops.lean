module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Base
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.Bundle
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RegionOp
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# StateSpace operations other than linear action

Definitions for *Arithmetic estimates* §E statements. `StateSpace` etc in Base.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit]
variable {ι κ : Type} {A : Arena} {t : Therm}

def DigitBand.rows (C : DigitBand (κ × ι)) :
    Labels C ≃+ ((j : κ) → Labels (C.pull (Prod.mk j))) where
  toFun x j i := x (j,i)
  invFun x e := x e.1 e.2
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

variable [Finite κ]

def DigitBand.pile (C : DigitBand (κ × ι)) (x : (j : κ) → A (Labels (C.pull (Prod.mk j)))) :
    A (Labels C) :=
  run C.rows.symm.toEquiv (packPi x)

variable [Finite ι]

namespace AmbientSpace

def pile (x : κ → AmbientSpace A t ι) : AmbientSpace A t (κ × ι) :=
  form t (fun n => (radial n).pile (fun j => (x j).rep n))

def gradeQ (x : AmbientSpace A t (ι ⊕ κ)) : AmbientSpace A t ι :=
  form t (fun n => Arena.gradeQ (radial n).divide.toEquiv (x.rep n))

def gradeK (x : AmbientSpace A t (ι ⊕ κ)) : AmbientSpace A t κ :=
  form t (fun n => Arena.gradeK (radial n).divide.toEquiv (x.rep n))

def shift (s : ℝ) (x : AmbientSpace A t ι) : AmbientSpace A (t.offset s) ι :=
  form _ (fun n => A.shift (x.rep n) s)

end AmbientSpace

namespace StateSpace

def pile (x : κ → StateSpace A t ι) : StateSpace A t (κ × ι) :=
  ofVal (AmbientSpace.pile (fun j => (x j).val))

def power (κ : Type) [Finite κ] (x : StateSpace A t ι) : StateSpace A t (κ × ι) := pile (fun _ => x)

def gradeQ (x : StateSpace A t (ι ⊕ κ)) : StateSpace A t ι := ofVal x.val.gradeQ

def gradeK (x : StateSpace A t (ι ⊕ κ)) : StateSpace A t κ := ofVal x.val.gradeK

def lowOut (x y : StateSpace A t ι) : StateSpace A t ι :=
  ofVal (AmbientSpace.form _ (fun n => Arena.lowOut (x.rho n) (y.rho n)))

def highOut (x y : StateSpace A t ι) : StateSpace A t ι :=
  ofVal (AmbientSpace.form _ (fun n => Arena.highOut (x.rho n) (y.rho n)))

def sliceLow (s : t.Span) (x : StateSpace A t ι) : StateSpace A (t.bottom s) ι :=
  ofVal (AmbientSpace.form _ (fun n => Arena.lowOut (x.rho n) (A.anchor _ s)))

def sliceHigh (s : t.Span) (x : StateSpace A t ι) : StateSpace A (t.top s) ι :=
  ofVal (AmbientSpace.form _ (fun n => Arena.highOut (x.rho n) (A.anchor _ s)))

/-- Central translation, changing interval (results assume equal width). -/
def rebase (t' : Therm) (x : StateSpace A t ι) : StateSpace A t' ι :=
  ofVal (AmbientSpace.form _ (fun n => A.shift (x.val.rep n) (t'.l - t.l)))

def shift (s : ℝ) (x : StateSpace A t ι) : StateSpace A (t.offset s) ι := x.rebase _

open scoped ENNReal

/-- D_s (first argument target, second source). -/
def Ds (s : ℝ) (x y : StateSpace A t ι) : ℝ≥0∞ :=
  ⨆ B, ENNReal.ofReal (Arena.D (A.shift (x.restrict B) (-s)) (y.restrict B))

def D (x y : StateSpace A t ι) : ℝ≥0∞ := x.Ds 0 y

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
