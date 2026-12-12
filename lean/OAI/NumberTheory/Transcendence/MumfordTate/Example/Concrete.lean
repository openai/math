module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Paths

/-!
# Data of the example from paper 1
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Example

open AlgebraicGeometry

def marks23 : Fin 2 → ℚˣ :=
  ![Units.mk0 2 (by norm_num), Units.mk0 3 (by norm_num)]

def real23 : Fin 2 → ℝ := ![Real.log 2, Real.log 3]

def logs23 : Fin 2 → ℂ := fun i => ↑(real23 i)

def choice23 : Choice (algebraMap ℚ ℂ) marks23 where
  logs := logs23
  exp_logs i := by
    fin_cases i <;> simp [logs23, real23, marks23] <;> exact Complex.exp_log (by norm_num)

/-- Geometry of ex:logs. The formulas in the analytic coordinate
state that we have taken the positive loop and the real paths. -/
structure Geometry23 : Prop where
  immersion : IsClosedImmersion (includeMarks marks23).hom
  loop (t) : (Gm.ptEquiv (Sp.pt (algebraMap ℚ ℂ)) (choice23.path none t) : ℂ) =
    Complex.exp (2 * Real.pi * Complex.I * (t : ℝ))
  paths (i t) : (Gm.ptEquiv (Sp.pt (algebraMap ℚ ℂ)) (choice23.path (some i) t) : ℂ) =
    ↑(Real.exp (real23 i * (t : ℝ)))

end OAI.NumberTheory.Transcendence.MumfordTate.Example
