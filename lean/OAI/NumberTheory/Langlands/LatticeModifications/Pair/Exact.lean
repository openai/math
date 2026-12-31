module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Vapor
public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.DSeries.DSeriesBasic

/-!
# Perturbing exact fast probes

Given the data of a `Gets` comparison, directly realize fast probes
as `Re Z + t χ` for sufficiently small `t`.
More precisely the *faster* deformations also have the prescribed real
charge. No claim about their imaginary parts (even if t is zero).
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Calibration _root_.Filter

theorem FlightPlan.read_stationary [BUP.Law] {I : Type} {U : UFrame I} [U.CI]
    {C : I → DGCat.{0}} [∀ i, Stable (C i)]
    {D : TriCat.{0}} {P : Price D} {K : BUP U C} {q : BUP.Prices C}
    (e : FlightPlan P K q) :
    e.read (fun X => (P.Z X).re) (fun i X => ((q i).Z X).re) := by
  rintro Y X ⟨i⟩
  beta_reduce
  rw [← e.display.charge Y, (K.nowPrice q _).Z_iso i, e.matchPrice.charge X]
  exact (Complex.continuous_re.tendsto _).comp (e.matchPrice.bulk.mp X.property).tendsto_Z

namespace Throttle

variable [BUP.Law]
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {I : Type} {U : UFrame I} [U.CI] [Serre.Available.{0}]
    {C : I → DGCat.{0}} [∀ i, Stable (C i)] {s : Format}
    {b : Base (U.ranked (fun _ => H)).cat} {x : Station b s}
    {K : BUP U C} {d : ∀ i, Device H s (C i).triCat}
    (a : Throttle x K d)
    {V : ∀ i, Submodule ℝ ((C i).triCat → ℝ)}
    (rek : ∀ i, Rekindling (d i).action (d i).price (V i))
    {χ : b.cat → ℝ} {B t : ℝ}

include rek

theorem stir_explicit {h : ∀ i, (C i).triCat → ℝ}
    (faster : ∀ i, h i ∈ V i ∧ Bound (d i).price (h i) B)
    (reads : a.read χ h)
    (small : |t| * B ≤ 1 / 100) :
    let k := fun i X => ((d i).price.Z X).re + t * h i X
    (∀ i, IgnitedPlus (d i).action (d i).price (k i)) ∧
      a.read (fun X => (x.price.Z X).re + t * χ X) k := by
  constructor
  · intro i
    exact rek i (t • h i) ((V i).smul_mem _ (faster i).1) fun X => by
      change |t * h i X| ≤ _
      rw [abs_mul]
      refine (mul_le_mul_of_nonneg_left ((faster i).2 X) (abs_nonneg _)).trans ?_
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right small ((d i).price.mass_nonneg _)
  · intro Y X g
    exact (a.toFlightPlan.read_stationary Y X g).add ((reads Y X g).const_mul _)

theorem stir (g : a.Gets V χ B) (small : |t| * B ≤ 1 / 100) :
    a.FastPlus (fun X => (x.price.Z X).re + t * χ X) := by
  obtain ⟨_, w, read⟩ := g
  exact ⟨_, a.stir_explicit rek w read small⟩

end Throttle
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
