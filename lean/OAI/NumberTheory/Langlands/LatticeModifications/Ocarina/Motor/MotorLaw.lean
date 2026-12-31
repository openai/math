module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Motor
public import OAI.NumberTheory.Langlands.ActionA.Internal
public import OAI.NumberTheory.Langlands.Law.LinearEval
import OAI.NumberTheory.Langlands.Law.Closed
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-! # Restriction of realizability -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Motor

open PIT Law
open scoped Ac

private theorem rk {p : Film} {X Y : p.Short.C} (f : Mor X Y) :
    (len p.Short.C).rk f = p.factor * (len p.C).rk (p.incl.map f) := by
  have s : p.incl.Scales p.factor⁻¹ :=
    ⟨p.clear.incl_exact, fun X => by rw [p.length,inv_mul_cancel_left₀ p.pos.ne'],
      inv_nonneg.mpr p.pos.le⟩
  rw [s.rk_mul,mul_inv_cancel_left₀ p.pos.ne']

variable {p : Film} {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  (w : Motor p N)

public theorem short_real [TensorMeasured N] [AllLengths N] (h : w.t.IsRealizable) :
    w.short.IsRealizable := by
  have h' := (Realizable.pull h p.incl).closed_smul p.pos.le
  change Realizable w.short.law
  convert h' using 1
  funext u
  exact rk _

end OAI.NumberTheory.Langlands.LatticeModifications.Ocarina.Motor
