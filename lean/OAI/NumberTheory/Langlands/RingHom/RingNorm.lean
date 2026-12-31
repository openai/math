module

public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.Trace.Defs

/-!
# Algebraic norm and trace for explicit base homomorphisms
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RingHom
open _root_.RingHom
open Langlands

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Algebra norm with explicit base hom. -/
def algebraNorm (f : R →+* S) : S →* R :=
  letI := f.toAlgebra
  Algebra.norm R

/-- Algebra trace with explicit base hom. -/
def algebraTrace (f : R →+* S) : S →+ R :=
  letI := f.toAlgebra
  (Algebra.trace R S).toAddMonoidHom

/-- Norm on units. -/
def normUnits (f : R →+* S) : Sˣ →* Rˣ :=
  Units.map f.algebraNorm

@[simp] theorem normUnits_val (f : R →+* S) (x : Sˣ) :
    (f.normUnits x).val = f.algebraNorm x := rfl

variable [Algebra R S]

theorem algebraNorm_algebraMap :
    (algebraMap R S).algebraNorm = Algebra.norm R := by
  rw [algebraNorm, toAlgebra_algebraMap]

theorem algebraTrace_algebraMap (x : S) :
    (algebraMap R S).algebraTrace x = Algebra.trace R S x := by
  rw [algebraTrace, toAlgebra_algebraMap]
  rfl

end OAI.NumberTheory.Langlands.RingHom
