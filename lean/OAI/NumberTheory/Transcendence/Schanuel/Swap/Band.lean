module

public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Criterion
public import OAI.NumberTheory.Transcendence.Schanuel.Calibration.Pattern
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

/-!
# Reference states for a split band
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter Calibration

variable (p : Plan) (X : ℕ → Type)
    [∀ n, Fintype (X n)] [∀ n, DecidableEq (X n)] [∀ n, Nonempty (X n)]
    [∀ n, Alphabet (X n)]
    (Lo Hi : ℕ → Type)
    [∀ n, Alphabet (Lo n)] [∀ n, Alphabet (Hi n)]
    (e : ∀ n, Lo n × Hi n ≃ X n)

def bandLamp : Lamp (bandRack X) where
  hi := p.block Hi
  lo := p.block Lo
  perm n b :=
    let P := p.pattern n
    (Equiv.prodComm _ _).trans <|
      (P.zipEquiv (Lo n) (Hi n) b).trans <|
      (P.embedEquiv (e n) b).trans (p.readLabel X n b)
  temp := p.K

lemma bandLamp_valid (h : p.Sized (bandRack X)) : (bandLamp p X Lo Hi e).Valid p where
  sized := h
  dy_hi := Eventually.of_forall fun n => (p.warm_block Hi n).dyadic
  dy_lo := Eventually.of_forall fun n => (p.warm_block Lo n).dyadic
  small := ⟨1, Eventually.of_forall fun n => ⟨(p.K_pos n).le, (one_mul _).symm.le⟩⟩

variable (n : ℕ) (E : ThermalSystem (p.sky n))
local notation "L" => bandLamp p X Lo Hi e
local notation "P" => p.pattern n

private lemma bandLamp_perm :
    MatrixIso.perm ((L).perm n) =
      swapG ⨟ (P).zip (Lo n) (Hi n) ⨟ (P).embed (e n) ⨟ p.readout X n := by
  unfold Pattern.zip Pattern.embed Plan.readout
  rw [MatrixIso.perm_swapG, MatrixIso.perm_seq, MatrixIso.perm_seq, MatrixIso.perm_seq]
  rfl

lemma bandLamp_on :
    (L).on p n E =
      run (p.readout X n) (run ((P).embed (e n)) (run ((P).zip (Lo n) (Hi n))
        (StateLimit.pure E ((P).ghz E (Lo n) 0 0) ⊠ StateLimit.pure E ((P).ghz E (Hi n) 0 1)))) := by
  symm
  rw [← run_seq, ← run_seq, ← run_swap, ← run_seq,
    Lamp.on, bulb, StateLimit.pure_run, StateLimit.pure_pack, bandLamp_perm]
  simp only [Pattern.ghz, mul_zero, mul_one, E.ghz_zero]
  rfl

lemma bandLamp_dist_sq :
    dist ((L).on p n E) (StateLimit.cold E _) ^ 2 * Real.log (p.K n) = width (Hi n) := by
  rw [Lamp.on, StateLimit.cold, StateLimit.dist_pure, bulb,
    ← E.run_cold ((L).perm n), ← E.pack_cold, dist_run, dist_pack_right]
  simpa [Pattern.ghz, E.ghz_zero] using! (P).dist_ghz_sq E (Hi n) zero_le_one (le_refl 0)

end OAI.NumberTheory.Transcendence.Schanuel.Swap
