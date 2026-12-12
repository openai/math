module

public import OAI.NumberTheory.Transcendence.Schanuel.ScalarTest.Basic

/-!
# Circuit identity for the full spark, and a bus identity
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter Register
open scoped Alphabet

namespace ScalarTest

variable {ι : Type} {M : DigitScale ι}
  (W : ScalarTest M) (s : Bool) {L : ι → ℕ}

open StateSpace Circuit

theorem spark_eq_run : W.spark s L =
    StateFamily.run (fun i => (bitsChart Unit (show L + M.N = _ from rfl) i).symm)
      (((W.rawTest s L).run (fun i => (ComplexDigits.unit (L i)).symm.toEquiv)).pack (StateFamily.anchor _ _ 1)) := by
  funext i
  rw [spark, MatrixAction.spark, StateFamily.run, StateFamily.pack, StateFamily.run, StateFamily.anchor, rawTest]
  rw [← run_seq, ← (M.arena i).run_anchor (ComplexDigits.unit (M.N i)).symm.toEquiv,
    ← run_par, ← run_seq]
  exact congrArg (run · _) (Equiv.ext fun _ => rfl)

end ScalarTest

theorem ComplexDigits.low_high_cross {α : Type} {m n k : ℕ} (h : m ≤ n) (x : ComplexDigits (m+k) α) :
    ComplexDigits.low (Nat.le_add_right n k) (ComplexDigits.high (Nat.add_le_add_right h k) x) =
      ComplexDigits.high h (ComplexDigits.low (Nat.le_add_right m k) x) := by
  suffices ∀ y : Bits (m+k),
      Bits.low (Nat.le_add_right n k) (Bits.high (Nat.add_le_add_right h k) y) =
        Bits.high h (Bits.low (Nat.le_add_right m k) y) from
    funext fun _ => Prod.ext (this _) (this _)
  intro y
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective y
  rw [Bits.high_intCast, map_mul, map_pow, map_ofNat, map_intCast,
    map_intCast, Bits.high_intCast, show n+k-(m+k)=n-m by omega]

end OAI.NumberTheory.Transcendence.Schanuel
