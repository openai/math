module

import OAI.NumberTheory.Langlands.MassBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Meter
public import OAI.NumberTheory.Langlands.DSeries.DMapTempo
import OAI.NumberTheory.Langlands.Wind

/-!
# Drift travel
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter Topology

variable {ι : Type} {U : UFrame ι} {C E : ι → TriCat.{0}} {A B : TriCat.{0}}
  {P : ∀ i, Price (C i)} {Q : ∀ i, Price (E i)}
  {V : Price A} {W : Price B}
  {F : ∀ i, C i ⥤ E i} {δ r : ℝ} {c : ι → ℝ}
  {X : ∀ i, C i} {x : A} {y : B}

/-- Pass a uniform movement estimate through output stamps, on one input. -/
theorem Drift.of_stamp
    (hr : 0 < r) (tc : Tendsto c U.f (𝓝 r))
    (v : (DSeries.now U C P).Stamp V X x)
    (w : (DSeries.now U E Q).Stamp W (fun i => (F i).obj (X i)) y)
    (e : ∀ᶠ i in U.f, TriCat.Exact (F i))
    (move : ∀ᶠ i in U.f, ∀ Z, Drift (P i) (Q i) (c i) δ Z ((F i).obj Z)) :
    Drift V W r δ x y := by
  have bound : ∀ᶠ i in U.f, ∀ Z, (Q i).mass ((F i).obj Z) ≤ ((1+δ)/(r/2))*(P i).mass Z := by
    filter_upwards [move,tc.eventually (lt_mem_nhds (half_lt_self hr))] with i mi ci Z
    rw [div_mul_eq_mul_div, le_div_iff₀' (half_pos hr)]
    exact (mul_le_mul_of_nonneg_right ci.le ((Q i).mass_nonneg _)).trans (mi _).mass

  constructor
  · exact fun hv => v.transport_ge w e bound (move.mono fun _ mi _ _ => (mi _).lower) hv
  · exact fun hv => v.transport_low w e bound (move.mono fun _ mi _ _ => (mi _).upper) hv
  · exact le_of_tendsto_of_tendsto (tc.mul w.tendsto_mass)
      (v.tendsto_mass.const_mul _) (move.mono fun _ mi => (mi _).mass)
  · exact le_of_tendsto_of_tendsto (((tc.ofReal.mul w.tendsto_Z).sub v.tendsto_Z).norm)
      (v.tendsto_mass.const_mul _) (move.mono fun _ mi => (mi _).charge)

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
