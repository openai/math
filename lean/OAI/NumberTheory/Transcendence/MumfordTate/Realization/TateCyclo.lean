module

public import OAI.NumberTheory.Transcendence.Deep.Fontaine.Plus
public import OAI.NumberTheory.Transcendence.Shared.ModCyc

/-! # Compatible Tate roots -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep
open Arith.Local

variable (p : ℕ) [Fact p.Prime]

/-- Standard roots of unity exp(2πi/pⁿ). -/
def tateCyclo : Cyclo p qbar where
  z n := tateRoot (p ^ n)
  start := by simpa using tateRoot_pow 1
  compat n := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [pow_succ]
    simpa [NeZero.pos (p ^ n)] using tateRoot_pow_div (dvd_mul_right (p ^ n) p)
  primitive := by
    have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    rw [pow_one]
    exact (isPrimitiveRoot_tateRoot p).geom_sum_eq_zero (Fact.out : p.Prime).one_lt

lemma tateCyclo_z (n) : (tateCyclo p).z n = tateRoot (p ^ n) := rfl

variable (ι : qbar →+* Qpbar p)

/-- Corresponding roots at ι in the integers of Qpbar. -/
abbrev tateCycloAt : Cyclo p (integers (Qpbar p)) :=
  ((tateCyclo p).map ι).integral

/-- Corresponding roots at ι in the integers of Cp. -/
abbrev tateCycloCp : Cyclo p (integers ℂ_[p]) :=
  (tateCycloAt p ι).map (algebraMap _ _)

lemma tateCycloAt_z (n) :
    ((tateCycloAt p ι).z n : Qpbar p) = ι (tateRoot (p ^ n)) := by
  rw [tateCycloAt, Cyclo.integral_z]
  rfl

lemma tateCycloCp_z (n) :
    ((tateCycloCp p ι).z n : ℂ_[p]) =
      algebraMap _ _ (ι (tateRoot (p ^ n))) := by
  rw [← tateCycloAt_z]; rfl

end OAI.NumberTheory.Transcendence.Deep
