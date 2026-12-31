module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Tower
public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Paint
public import OAI.NumberTheory.Langlands.DiscriminantBound
import OAI.NumberTheory.Langlands.Panel.PanelBookProof
import OAI.NumberTheory.Langlands.Panel.EvalProof
import OAI.NumberTheory.Langlands.Panel.PanelSplitProof

/-!
Shared ingredients for height and smooth closures.
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP

open Real (log)

attribute [local instance] Panel.bookAPI Panel.splitAPI

public theorem mirrors : Mirrored := by
  intro _ _ _ _ _ _ _ _ _ _ _ P X ι _ E a
  exact P.models_eval E a

-- log equality following Vertical.Glue (avoid importing vertical proofs)
private theorem logRD (F : Type) [Field F] [NumberField F] :
    log (NumberField.rootDiscr F) = PNT.logRD F := by
  have h : (0 : ℝ) < |(NumberField.discr F : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero _))
  rw [NumberField.rootDiscr_def, Int.cast_abs, Real.log_rpow h, mul_comm, PNT.logRD, div_eq_mul_inv]

public theorem linearRD [PNT.DiscBound] : LinearRD := by
  intro b hb
  let s := (hb.image FinPlace.p).toFinset
  let c : ℝ := ∑ p ∈ s, log (p : ℕ)
  refine ⟨max 1 c, (by positivity), fun F hf => ?_⟩
  have h : UnramifiedOutside F s :=
    fun v hv => hf _ (fun e => hv (Set.Finite.mem_toFinset _ |>.mpr ⟨_, e, rfl⟩))
  rw [logRD]
  apply (PNT.DiscBound.upper h).trans
  have hp : 0 ≤ log F.d := Real.log_nonneg (by exact_mod_cast F.d_pos)
  change log F.d + c ≤ _
  linarith [le_max_right (1:ℝ) c,
    mul_le_mul_of_nonneg_right (le_max_left (1:ℝ) c) hp]

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
