module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.JetOp
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole.Rad

/-!
# Descending to lower moments

Why it suffices to match moments at order N. Multiplication by t
intertwines with an eigenvalue shift. As a result we can match also
at N-1 (and so on), at the cost of one jet order per step.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole

open ArithmeticGeometry.Langlands.Sen.CC Module Module.End Matrix

variable [PeriodRings] {p : ℕ} [Fact p.Prime] {d : Type}
  (D : Dynamics p d)

local notation "S" => Jet D.K
local notation "V" J:max => d → S J
local notation "t" => Jet.t D.K
local notation "Q" => ℚ_[p]

variable {J : ℕ} (q : ℕ → ℚ_[p])

local notation "A" => op D J

open Polynomial

lemma binom_op (i : ℕ) (x) :
    aeval A (Ring.choose (X : Q[X]) i) x = D.binom J i x := by
  let r : End D.K (V J) →ₐ[Q] End Q (V J) :=
    { toFun f := f.restrictScalars Q
      map_zero' := rfl
      map_add' _ _ := rfl
      map_one' := rfl
      map_mul' _ _ := rfl
      commutes' _ := rfl }
  have h : Polynomial.map (algebraMap Q D.K) (Ring.choose X i) = Ring.choose X i := by
    simpa using Ring.map_choose (mapRingHom (algebraMap Q D.K)) X i
  change aeval (r (D.D J)) _ x = _
  rw [aeval_algHom_apply, ← aeval_map_algebraMap D.K, h]
  rfl

lemma mix_wave [DecidableEq d] (k : ℕ) (i j : d) :
    mix q (D.coeff J) k i j = wave A q k (Pi.single j 1) i := by
  simp only [mix, Matrix.sum_apply, Matrix.smul_apply, wave, rad, map_sum, map_smul,
    LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply, Pi.smul_apply, binom_op]
  rfl

variable [Fintype d] {n N : ℕ} (R : Matrix d d (Jet D.K J))

lemma match_lower
    (h : ∀ x, wave A q N x = R *ᵥ wave A (spike n) N x) {k : ℕ} (hk : k ≤ N) (x) :
    t J ^ (N-k) • wave A q k x = t J ^ (N-k) • (R *ᵥ wave A (spike n) k x) := by
  induction hk using Nat.decreasingInduction generalizing x with
  | self => rw [h]
  | of_succ k hk ih =>
    have step (q : ℕ → Q) :
        wave A q (k+1) (t J • x) =
          t J • wave A q k x + t J • wave A q (k+1) x :=
      wave_succ _ _ _ _ (left_t D J) _ _
    have e := ih (t J • x)
    rw [step, step, mulVec_add, mulVec_smul, mulVec_smul] at e
    have sw (y z : V J) (m : ℕ) :
        t J ^ m • (t J • y + t J • z) =
        t J ^ (m+1) • y + t J • t J ^ m • z := by
      rw [smul_add, pow_succ, mul_smul, smul_comm _ _ z]
    rwa [sw, sw, show N - (k+1) + 1 = N-k by omega, ih, add_left_inj] at e

public theorem chord_of_top [DecidableEq d]
    (h : ∀ x, wave A q N x = R *ᵥ wave A (spike n) N x) :
    Chord D J N n q R := by
  intro k hk
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, mix_wave, smul_sub,
    Matrix.zero_apply, sub_eq_zero]
  exact congrFun (match_lower D q R h hk (Pi.single j 1)) i

end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Pole
