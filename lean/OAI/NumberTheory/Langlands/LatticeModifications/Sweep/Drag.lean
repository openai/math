module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
public import OAI.NumberTheory.Langlands.Price.Distance
import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Clutch
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic
import OAI.NumberTheory.Langlands.Price.Compare
import OAI.NumberTheory.Langlands.MassBasic

/-!
# Uniform boundedness at a pair of prices
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- Price changes within a dial have bounded cost. -/
def Dial.Running (X : Dial) (ρ : ℍ → ℍ → ℝ) : Prop :=
  ∀ z w, (X.price z).Close (X.price w) (ρ z w)

variable {m : Meter}

/-- Even at low prices, a uniform bound holds if the dial costs,
aperture and absolute width are bounded and the ribbon factor
is bounded below. -/
lemma Meter.uniform_toll (ok : m.OK)
    (ρ : ℍ → ℍ → ℝ) (z w : ℍ)
    (B : ℝ) {ε : ℝ} (h : 0 < ε) :
    ∃ K : ℝ, ∀ {X Y : Dial} {f : X.C ⟶ Y.C} {a b r : ℝ},
      X.Running ρ → Y.Running ρ → a + |b| ≤ B → ε ≤ r →
      m.Clutches X Y f.obj a b r →
      f.Toll (X.price z) (Y.price w) K := by
  have hm := lt_of_lt_of_le zero_lt_one ok.2
  let u : ℍ := ⟨⟨0,max (m.R * B) 1⟩,zero_lt_one.trans_le (le_max_right ..)⟩
  let c := max 1 (2/ε)
  refine ⟨ρ z u + c + ρ u w, ?_⟩
  intro X Y f a b r x y l e clutch
  have sm : m.Small u a b 1 := by
    refine ⟨one_pos,le_rfl,?_⟩
    rw [Real.one_rpow, mul_one]
    exact (mul_le_mul_of_nonneg_left l hm.le).trans (le_max_left ..)


  have hi : f.Toll (X.price u) (Y.price u) c := by
    refine ⟨?_,?_⟩
    · have S : (X.price u).Sends (Y.price u) f.h 1 :=
        Drift.sends (clutch _ _ sm)
      exact S.mono (le_max_left ..)
    · intro v
      have : (Y.price u).mass (f.obj v) ≤ 2 / ε * (X.price u).mass v := by
        rw [div_mul_eq_mul_div, le_div_iff₀ h, mul_comm]
        exact (mul_le_mul_of_nonneg_right e ((Y.price u).mass_nonneg _)).trans
          (by simpa [show (1:ℝ)+1=2 by norm_num] using (clutch _ _ sm v).mass)
      exact this.trans (mul_le_mul_of_nonneg_right
        ((le_max_right .. : 2 / ε ≤ c).trans (by linarith [Real.add_one_le_exp c]))
        ((X.price u).mass_nonneg _))
  simpa using (((DMap.toll_id_of_close (x _ _)).trans hi).trans (DMap.toll_id_of_close (y _ _)))

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
