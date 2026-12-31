module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MixerLamp

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll

open Filter Supply Cube
open scoped Ac




variable {B : Bench} {p : Lamp B} {w : p.eye.Power} {J : Type} [Fintype J]
  {E : J → B.N}

lemma mix {X : J → p.C} {Y} (l : p.Full)
    (i : Nonempty (IsoA ((Lamp.mixer w E).fuse.obj X) Y)) :
    p.ν Y = ∑ j, B.rank (E j) * p.ν (X j) := by
  rw [← p.ν_iso i.some]
  refine (l.mix_ν ..).trans (Finset.sum_congr rfl (fun _ _ => mul_comm ..))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Payroll
