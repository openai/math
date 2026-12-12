module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Implementation
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Ops

/-!
# Linear action on the pad

Definitions for *Arithmetic estimates* statements. Real matrices act actively on labels.
Complex matrices on complex wires: `StateSpace.label` similarly active on labels,
`StateSpace.wire` the wire convention of §G.1 (complex inverse transpose on labels).
Two reals with false = real part, true = imaginary part.

For theorems about `ComplexState` expressed with real matrices and real wires one
can work directly on `StateSpace`. `x.Maxwell` complex, `x.RMaxwell` real.
E.g. `StateSpace.tensor x y` puts complex tensors on (real wires of x) ⊕
(real wires of y); `StateSpace.ctensor` on the real wires of the complex direct sum.
Use `StateSpace.sliceLow`, `StateSpace.lowOut`, `StateSpace.Ds` etc. directly on complex pads.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

variable [Digit]
variable {ι κ : Type} {A : Arena} {t : Therm}

def realify (g : Matrix κ ι ℂ) : Matrix (κ × Bool) (ι × Bool) ℝ :=
  Matrix.of (fun p q => let z := g p.1 q.1
    match p.2, q.2 with
    | false, false => z.re
    | false, true => -z.im
    | true, false => z.im
    | true, true => z.re)

open scoped Classical in
def dialMatrix (ι : Type) (t : ℝ) : Matrix ι ι ℝ := Real.exp t • (1 : Matrix ι ι ℝ)

open scoped Classical Kronecker in
def mixMatrix {R : Type} [Semiring R] (ι : Type)
    (g : Matrix κ κ R) := g ⊗ₖ (1 : Matrix ι ι R)

namespace StateSpace

section
variable [Fintype ι]

/-- Implementation at all radii some uniform bound. -/
def BatchCode (g : Matrix ι ι ℝ) (p : (n : ℕ) → Equiv.Perm (box ι n)) : Prop :=
  ∃ K, ∀ n, Implements K g (p n)

def code (g : Matrix ι ι ℝ) : (n : ℕ) → Equiv.Perm (box ι n) := by
  classical
  exact if h : ∃ p, BatchCode g p then h.choose else fun _ => Equiv.refl _

/-- Act by the implementation chosen above (unit determinant case). -/
def actUnit (g : Matrix ι ι ℝ) (x : StateSpace A t ι) : StateSpace A t ι :=
  ofVal (AmbientSpace.form _ (fun n => run (code g n) (x.rho n)))

def balanced [DecidableEq ι] (g : Matrix ι ι ℝ) (x : StateSpace A t ι) : StateSpace A t ι :=
  (actUnit (Matrix.fromBlocks g 0 0 g⁻¹) (x.tensor x)).gradeQ

end

variable [Finite ι]

def act (g : Matrix ι ι ℝ) (x : StateSpace A t ι) : StateSpace A t ι := by
  classical
  letI := Fintype.ofFinite ι
  exact balanced g x

/-- Scalar dilation by `exp s` on labels. Write `StateSpace.dial` also for complex. -/
def dial (s : ℝ) (x : StateSpace A t ι) : StateSpace A t ι := x.act (dialMatrix ι s)

def normalizedLow (x y : StateSpace A t ι) : StateSpace A t ι :=
  (x.lowOut y).dial (-Real.log (Real.sqrt 2))

def normalizedHigh (x y : StateSpace A t ι) : StateSpace A t ι :=
  (x.highOut y).dial (Real.log (Real.sqrt 2))

def RMaxwell (x : StateSpace A t ι) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : Matrix κ κ ℝ), star g * g = 1 →
    (x.power κ).act (mixMatrix ι g) = x.power κ

end StateSpace

abbrev ComplexState (A : Arena) (t : Therm) (ι : Type) [Finite ι] := StateSpace A t (ι × Bool)

namespace StateSpace

variable [Finite ι] [Finite κ]

def label (g : Matrix ι ι ℂ) (x : ComplexState A t ι) : ComplexState A t ι :=
  x.act (realify g)

def wire (g : Matrix ι ι ℂ) (x : ComplexState A t ι) : ComplexState A t ι := by
  classical
  letI := Fintype.ofFinite ι
  exact x.label (g⁻¹).transpose

def creindex (e : ι ≃ κ) (x : ComplexState A t ι) : ComplexState A t κ :=
  StateSpace.reindex (e.prodCongr (Equiv.refl _)) x

def ctensor (x : ComplexState A t ι) (y : ComplexState A t κ) : ComplexState A t (ι ⊕ κ) :=
  (StateSpace.tensor x y).reindex (Equiv.sumProdDistrib _ _ _).symm

def cgradeQ (x : ComplexState A t (ι ⊕ κ)) : ComplexState A t ι :=
  (StateSpace.reindex (Equiv.sumProdDistrib _ _ _) x).gradeQ

def cgradeK (x : ComplexState A t (ι ⊕ κ)) : ComplexState A t κ :=
  (StateSpace.reindex (Equiv.sumProdDistrib _ _ _) x).gradeK

def cpile (x : κ → ComplexState A t ι) : ComplexState A t (κ × ι) :=
  (StateSpace.pile x).reindex (Equiv.prodAssoc _ _ _).symm

def cpower (κ : Type) [Finite κ] (x : ComplexState A t ι) : ComplexState A t (κ × ι) :=
  cpile (fun _ => x)

def Maxwell (x : ComplexState A t ι) : Prop :=
  ∀ {κ : Type} [Fintype κ] [DecidableEq κ] (g : Matrix κ κ ℂ), star g * g = 1 →
    (x.cpower κ).label (mixMatrix ι g) = x.cpower κ

end StateSpace

/-- Tensor square as a complex state. -/
def StateSpace.toComplex [Finite ι] (x : StateSpace A t ι) : ComplexState A t ι :=
  (x.power Bool).reindex (Equiv.prodComm _ _)

end OAI.NumberTheory.Transcendence.PeriodBounds
