module

public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.Central.CentralShift
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.HorizontalPacket.Robustness
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Lists
public import OAI.NumberTheory.Vojta.Unbounded.LinearForms.TransportPrice.Endpoint
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.Incompatibility
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.SignedSums
import OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction.EncodedShifts
import OAI.NumberTheory.ABC.Polar.Signs

/-!
# Combining to prove the finite obstruction

Use encoding and reachability to feed the clash lemma.
We choose the polarization width after fixing degree, radius and
saving factors (through S), after k and after the axes.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction

open OAI.NumberTheory.ABC NumberField Filter

private theorem signs {S : ℝ} (hS : 10 ^ 10 ≤ S) (Axis : Type) [Fintype Axis] (n₀ : ℕ) :
    ∃ σ : Scale, σ.S = S ∧ n₀ ≤ σ.n ∧
      ∃ A : Fin σ.n → Axis → ℤ, (∀ i x, |A i x| = 1) ∧ Polar.Moments A := by
  let Q := 2 ^ (1 + Fintype.card Axis + n₀)
  have hQ : 1 + Fintype.card Axis + n₀ < Q := Nat.lt_two_pow_self
  have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide) _
  refine ⟨⟨S, hS, Q ^ 2, by omega⟩, rfl, show n₀ ≤ Q ^ 2 by omega, ?_⟩
  exact Polar.signs Q (by omega) ⟨_, rfl⟩ Axis _ (by omega) (dvd_refl _)

public theorem combine (enc : Encoding.ConstantJetBound) (shift : Central.ShiftBound)
    (decks : HorizontalPacket.RobustPacketExistence) (price : TransportPrice.NoTransport) :
    ListObstruction := by
  intro s _ hs u hu
  have hs' : 2 ≤ s := by omega
  obtain ⟨r, hr, boot⟩ := light enc hs' hu
  obtain ⟨d, shape, inst, reach⟩ := reach shift hs hr
  filter_upwards [eventually_ge_atTop (10 ^ 10), reach] with S hS reach
  filter_upwards [eventually_ge_atTop 1, reach] with k hk reach
  intro Axis _ _ _ n₀
  obtain ⟨σ, hσ, hn, A, hA, mom⟩ := signs hS Axis n₀
  obtain ⟨hd, connect⟩ := reach σ hσ
  have hk' : 0 < (k : ℝ) := by positivity
  obtain ⟨C, boot⟩ := boot k hk' Axis
  refine ⟨σ, hσ, hn, C, ?_⟩
  intro K _ _ z H _ lifts
  let y (i : Fin σ.N) (j : Fin σ.n) := ∑ x, (A j x : 𝓞 K) * z i x
  have hh (i) : 1 ≤ H i / k ∧
      ∀ j, Encoding.Encoded s r (y i j) (3 * (H i / k)) (H i / k) := by
    obtain ⟨L, _, _, f, t, e, small, high⟩ := lifts i
    obtain ⟨h, sum⟩ := boot K L f t _ _ e small high
    exact ⟨h, fun j => sum _ (hA j)⟩
  have hH (i) : 1 ≤ H i :=
    le_trans (by exact_mod_cast hk) ((one_le_div hk').mp (hh i).1)
  exact clash price decks hs' hd hH mom (fun _ _ => rfl)
    (connect K H y (fun i => (hh i).1) (fun i => (hh i).2))

end OAI.NumberTheory.Vojta.Unbounded.LinearForms.FiniteObstruction
