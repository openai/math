module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ShootTape
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-! # Shoots as Tape, equations -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

namespace Shoot

variable {a b c : Grain M.N}

theorem tape_seq (f : Shoot M a b) (g : Shoot M b c) :
    (f.seq g).tape = f.tape.seq g.tape := by
  apply Tape.ext
  intro i
  apply Mat.ext
  intro _ _
  symm
  change ((f.tape.val i).seq (g.tape.val i)).at () () = _
  erw [Mat.seq_at]
  change ∑ _ : Unit, _ = _
  rw [Fintype.sum_unique]
  rfl

theorem tape_id (a) : (Shoot.id M a).tape = Tape.id M a.box := by
  apply Tape.ext
  intro i
  apply Mat.ext
  intro _ _
  symm
  exact Mat.id_same ..

theorem tape_same {U} {f g : Shoot M a b} :
    f.tape.Same U g.tape ↔ f.Same U g := by
  constructor <;> intro h <;> filter_upwards [h] with i e
  · exact congrArg (fun m => m.at () ()) e
  · exact Mat.ext fun _ _ => e

end Shoot

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
