module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Lifts
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Factory
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Matches.Match
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Readdress
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Spoke

/-!
# Rotor lift assembly

Given the emitter-oriented producer, price and place matches to a
primal seat at each level, and a reversal principle, deduce `Lifts`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity

/-- Reversal principle: an emitter mounting can be reversed so as to
transport fork certificates whenever prices and places match. -/
def ReturnLaw : Prop :=
  ∀ (R Q : Arith) [Ambient R] [Ambient Q] (r : Reversal R Q)
      (S : Static) (M : Mount S R), M.Valid →
    ∃ N : MountOp S Q, N.Valid ∧
      ∀ (G I : Type) (V : Reel R G) (away : Set R.Place)
        (K : Sky) (k : Seat Q K) (f : K.G → G), Matches V away r k f →
        ∀ (P : Palette S G I) (t : Fork M.r P.toStock) (C B τ : ℝ),
          Runs V away M P t C B τ → ∃ s, OK k N (along P f) s C B τ

variable [PeriodRings] (Geo : ∀ {R K}, Seat R K → Prop)

/-- For each interpolation input, one emitter producer and primal seats
with price matches there for each level, uniform sky constant and good primes. -/
def Supply : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (X : Interp.Input ℓ),
    ∃ (R Q : Arith) (_ : Ambient R) (_ : Ambient Q) (r : Reversal R Q)
      (V : ∀ F : GField, Reel R F.G) (away : Set R.Place)
      (S : Static) (M : Mount S R) (c : Climate S),
      M.Valid ∧ c.Valid ∧ Factory V away M c X ∧
      ∃ (good : Set Nat.Primes), good ⊆ X.good ∧ good ∈ Filter.cofinite ∧
        ∃ C₀ : ℝ, ∀ C ≥ C₀,
          ∀ n : ℕ, 0 < n →
          ∃ (K : Sky) (k : Seat Q K) (f : K.G →* (X.ρ.level n).G),
            Matches (V _) away r k f ∧ Function.Surjective f ∧
            Finite K.G ∧ SkyBound K C ∧ Geo k ∧
            (∀ p ∈ good, K.good p ∧
              IsConj ((X.ρ.level n).proj (Interp.fr p)) (f (K.frob p)))

theorem lifts_of_supply (ret : ReturnLaw) (hs : Supply Geo) : Lifts Geo := by
  intro ℓ inst X
  obtain ⟨R, Q, iR, iQ, r, V, away, S, M, c, hM, hc, emit, good, sub, cofin, Cs, seat⟩ :=
    hs ℓ X
  obtain ⟨N, hN, transfer⟩ := ret R Q r S M hM
  obtain ⟨Ce, make⟩ := emit
  let C := max 1 (max Cs Ce)
  refine ⟨C, le_max_left .., good, cofin, fun n hn => ?_⟩
  obtain ⟨K, k, f, hf, surj, fin, sk, geo, frob⟩ :=
    seat C (le_max_of_le_right (le_max_left ..)) n hn
  have level := X.ρ.carries_level X.geom.isContinuous n
  let a := level.liftHom (f := X.ρ.red n)
  refine ⟨K, S, Q, iQ, k, N, c, spoke a ∘ f, fin, sk, geo, hN, hc, ?_, ?_⟩
  · intro p hp
    obtain ⟨kp, conj⟩ := frob p hp
    obtain ⟨z, ez⟩ := isConj_iff.mp conj
    refine ⟨kp, ?_⟩
    rintro g h ⟨y, rfl⟩
    rw [X.a_red (sub hp), pow_one, ← level.liftHom_proj (f := X.ρ.red n)]
    apply pulse_contact
    refine ⟨f y * z, ?_⟩
    rw [map_mul, map_mul, map_mul, map_inv, ← ez, mul_inv_rev]
    simp only [mul_assoc]
  · intro I iI iI' w hw B τ hB hτ hx
    have enc := encoding_make X.ρ _ a (level.liftHom_proj (f := X.ρ.red n)) hn w hw
    obtain ⟨t, run⟩ := make C (le_max_of_le_right (le_max_right ..)) n I
      (w.make (spoke a)) enc B τ hB hτ (frame_of_surjective w (spoke a) surj hx)
    exact transfer _ I _ away K k f hf _ t C B τ run

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
