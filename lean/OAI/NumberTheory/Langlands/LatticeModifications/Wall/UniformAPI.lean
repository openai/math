module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WTBasicAPI.BasicAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Volume

/-!
# Uniform charge control

Pricing the principal direction is enough; constants controlled by cost
through that direction.
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Lab AG

namespace Dial
variable {R : Roster} {S : Shape R} {σ : Type}

/-- Can pay for principal direction spending at most M in each coordinate. -/
def Riches (d : Dial S σ) (M : ℝ) : Prop :=
  ∃ x, d.width x = S.principal ∧ ∀ a, |x a| ≤ M

def principalBound (S : Shape R) (M : ℝ) : ℝ :=
  ∑ j, |S.principal j| * M

open Classical in
lemma rich {d : Dial S σ} {M : ℝ}
    (h : ∀ j : S.Panel, ∃ x, d.width x = Pi.single j 1 ∧ ∀ a, |x a| ≤ M) :
    d.Riches (principalBound S M) := by
  choose x hx hw using h
  refine ⟨∑ j, S.principal j • x j, ?_, fun a => ?_⟩
  · rw [map_sum]
    simp_rw [map_smul,hx]
    funext i
    simp [Finset.sum_apply,Pi.smul_apply, Pi.single_apply]
  · rw [Finset.sum_apply]
    refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left (hw j a) (abs_nonneg _)

end Dial

open WTProgram

class WTUniformAPI (R : Roster) [BM (Space R.k)] [WTProgram R] : Prop where
  bound {S : Shape R} (A : Ordnance S) (ok : A.WTReady)
      (i : R.I) (j : ℕ) (e : (S.profile i).Aux → ℕ)
      (z : MarkCH A.D.wtRep (S.profile i).word) (T : Tariff) (M : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {σ : Type} [Finite σ] (d : Dial S σ)
      (_hd : d.Valid) (_w : d.Riches M) ⦃μ y m r⦄,
        (A.alcove d).Trusted μ → μ.Affords T y m →
        0 < r → (∀ u, r ≤ y u) →
          ‖run A d i j e μ z‖ ≤ C * m / r ^ j

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
