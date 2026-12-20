module
public import OAI.NumberTheory.ShaFiniteness.Initial.Send
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse

/-!
# Full rank sentinel
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Setup
open OAI.NumberTheory.RankCircuits NSA Square Growth

set_option synthInstance.maxSize 4096

private theorem inj {I K : Type} [Finite I] [Field K] (A B : Matrix I I K) :
    letI := Fintype.ofFinite I
    ∀ [DecidableEq I], B * A = 1 → Function.Injective A.mulVec := by
  intro _ h
  let := Fintype.ofFinite I
  apply Function.LeftInverse.injective (g := B.mulVec)
  intro x
  rw [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]

open Classical in
theorem send_full (u : Setup) {A : u.d.R} (p : A.Pure) (h : IsUnit A) :
    u.params.Full (u.send A) := by
  have l := (u.send_mul p.inverse.supp p.supp).symm
  rw [Ring.inverse_mul_cancel _ h, u.send_one] at l
  standardize with l
  exact @inj _ _ _ _ _ _ (fun _ _ => Classical.propDecidable _) l

end OAI.NumberTheory.ShaFiniteness.Init.Setup
