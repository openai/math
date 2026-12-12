module

public import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Innovations
import OAI.NumberTheory.Transcendence.Schanuel.ModeTests.Evaluation

/-! # Proof of packet comparison (§K5)
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.ModeTests

open Tensor
open Calibration Presentation Window Filter ShiftedLattice

public theorem Law.of_estimates [HasInterchange] : Law := by
  constructor
  intro p _ _ f w X r P m _ _ j hf hX hr hp hm x y hx hy M h s s'

  have tune (z : On f (Modes X (full P m))) (hz : ModeExpr f w X r (full P m) z) :
      Tuned f (Modes X (full P m)).dim _ (DistanceTest.slot X r P m j) (innovation j z) := by
    refine (hz.tuned hr).slot X r P m j _ (fun i _ =>
      (scan_peer (P (f.n i)) (m (f.n i)) (X.post p (f.n i))).fits) ?_
    intro i s t
    unfold innovation
    rw [← Cell.val_shift, ← Cell.val_shift, ← scan_shift, scan_val]
    rfl

  refine Tuned.distance (Signal.slot X P m hf hX hp hm)
    (tune x hx) (tune y hy) (M := M) ?_ s s'
  exact h.mono fun i hi t => (scan_flag (W := f.env i t) (m := m (f.n i))
    (X := X.post p (f.n i))).strip (hi t) (j (f.n i))

end OAI.NumberTheory.Transcendence.Schanuel.ModeTests
