module

public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Take

/-!
# Frobenius periodicity of the actual trajectory
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate

open Digit

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  (X : l.Plate a s) (d : S.Dial)

private lemma traj_turn (b) (u : ℝ) (k : ℤ) :
    Coil.twist p k ((X.traj d b).M (u + k * logP p)) = (X.traj d b).M u := by
  have h := Coil.ft_amplitude d X.z b u k
  cases b with
  | none =>
    change Coil.twist _ _ (X.mainM _ _) = X.mainM _ _
    unfold mainM mainAt
    rw [Cursor.main_turn]
    simp only [Coil.amplitude] at h
    rw [map_mul, map_mul, Coil.twist_rat, Coil.twist_scalar, h, ← Coil.twist_add]
    simp
  | some i =>
    change Coil.twist _ _ (X.auxM _ _ _) = X.auxM _ _ _
    unfold auxM auxAt
    rw [Cursor.aux_turn]
    simp only [Coil.amplitude] at h
    rw [map_mul, Coil.twist_scalar, h]
    split
    · rw [← Coil.twist_add]
      simp
    · rw [map_one]

public lemma path_turn (b) (j u : ℝ) (k : ℤ) :
    (X.path d b j).M (u + k * logP p) =
      Coil.twist p (-k) ((X.path d b j).M u) := by
  change (X.traj d b).M (_ + j) = Coil.twist _ _ ((X.traj d b).M (u+j))
  rw [add_right_comm, ← X.traj_turn d b (u+j) k, ← Coil.twist_add, neg_add_cancel,
    Coil.twist_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Plate
