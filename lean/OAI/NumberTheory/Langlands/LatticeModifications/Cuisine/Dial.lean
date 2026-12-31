module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Swarm
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fire
public import OAI.NumberTheory.Langlands.Dial

/-!
# Scalar action belongs to Tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

open Supply PIT
open scoped Ac

variable {I : Type} {M : Machine I}

def dialTape (a : Batch M.N)
    (f : ∀ i, (M.bench i).Arr (tUnit _) (tUnit _)) :
    Tape M a a :=
  fun i => Mat.rows (fun i => i) fun _ =>
    Ent.ofEq _ _ rfl ((M.bench i).A.dial _ (f i))

theorem fire_dialTape (a : Batch M.N)
    (f : ∀ i, (M.bench i).Arr (tUnit _) (tUnit _)) (i : I) :
    M.fire i ((dialTape a f).val i) =
      (M.bench i).A.dial (M.wire i (a i)) (f i) := by
  apply M.fire_ext
  intro j k
  simp only [dialTape, Tape.val]
  rw [← Mor.seq_assoc, Active.dial_nat, Mor.seq_assoc, ← AF.map_seq]
  by_cases h : j = k
  · subst k
    rw [Machine.into_off, AF.map_aid, Mor.seq_aid, Mat.rows_same,
      Ent.ofEq, Ent.eval, Car.act_regrade, Car.act_pure]
    apply Active.dial_wr
  · rw [M.into_off_ne _ _ h, AF.map_zero, Mor.seq_zero, Mat.rows_ne _ _ h, Ent.eval_zero]
