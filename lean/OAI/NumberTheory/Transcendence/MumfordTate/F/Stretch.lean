module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Sensor
public import OAI.NumberTheory.Transcendence.MumfordTate.L.BlockGate
public import OAI.NumberTheory.Transcendence.MumfordTate.L.Stretch
public import OAI.NumberTheory.Transcendence.Compiler.Slots.Spec

/-!
# Frobenius simulation contract

Putting the measurements and the jet-length change together (paper 1
§F.5+8+9). For any sufficiently large prime (after fixing a core), any
level with good reduction, and any split raw block associated to that
level.

* The geometric Frobenius and the crystal gauge move the top torsion
  label and de Rham parameter, respectively.
* The script parameters change in a way common to all top labels and
  de Rham parameters.
* The tape itself must be adjusted (p-adic congruence).

Then stacking the old gates can be simulated with a longer jet at the new
gate, with the stated rank and error. Here the small prime exclusions
depend **only** on the core (not on the level). The asymptotic threshold
on jet length can depend on all the data, but for convenience we give
uniformity in the parameters as well as tape centers (on bounded sets).
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open L Matrix Filter Compiler Compiler.Slots

section

variable {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
  {C : Core T F} {ρ : GQ →* GL T ZHat} {n : ℕ} [NeZero n]
  {p : ℕ} [Fact p.Prime]
local notation "K" => ℂ_[p]

def Stretches (B : Block C ρ n) (κ : qbar →+* K) (A : GL T K) (g : GQ) : Prop :=
  ∀ (q : ℕ) (sc : Script T F) (k ℓ : ℕ)
    (V : ℝ) (_ : Cap (St F (Bott F n) k) (Mem T F k) sc.len V)
    (δ : ℝ), 0 < δ →
    ∃ mutate : (ℕ → K) → (ℕ → K), ∀ R : ℝ,
      ∀ᶠ m : ℕ in atTop,
        ∀ u (z : T → K) (a : ℕ → K), ‖z‖ ≤ R → (∀ i, ‖a i‖ ≤ R) →
          ∀ t t', Tape.PPair t t' sc.len ℓ →
            CloseFrom
              (16 * (t.depth + 1) * (sc.len + 1) * (C.Q.natDegree + 1) * δ * p ^ ℓ * m * V)
              (-(Real.log p * δ * m / 2))
              (stack (fun _ : Fin (p ^ ℓ) => B.gate κ u q z sc a k t m))
              (B.gate κ (labAct ρ (g ^ ℓ) u) q ((A ^ ℓ).val *ᵥ z)
                sc (mutate a) k t' (p ^ ℓ * m))

end

class Stretch : Prop where
  run {T F : Type} [Fintype T] [DecidableEq T] [Fintype F] [DecidableEq F]
      (C : Core T F) :
    ∀ᶠ p : ℕ in atTop, ∀ [Fact p.Prime]
      {κ : qbar →+* ℂ_[p]} {A : GL T ℂ_[p]} {g : GQ},
      CrystalGauge C A → MatchesFrob κ g →
      ∀ {ρ : GQ →* GL T ZHat} {n : ℕ} [NeZero n] {l : Level C ρ n}
        (_ : GoodModel C.toBase l.A p) (s : Split l), Stretches s.toBlock κ A g

end OAI.NumberTheory.Transcendence.MumfordTate.F
