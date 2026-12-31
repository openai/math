module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointLease

/-!
# Point leases: an upper-bound certificate

In a fixed viewport; at all depths. Includes integrating the bound,
so payment at any aperture implies payment at smaller ones.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lease

open Filter Topology

lemma integral_upper {r F : ℝ → ℝ} (hc : Continuous r)
    (hm : MonotoneOn r (Set.Ici 0))
    (h : ∀ ⦃x y⦄, 0 ≤ x → x ≤ y → F y - F x ≤ (y - x) * r y)
    {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    F y - F x ≤ ∫ t in x..y, r t := by
  have main (n : ℕ) : F y - F x ≤ (∫ t in x..y, r t)
      + (2:ℝ)⁻¹ ^ n * ((y - x) * (r y - r x)) := by
    induction n generalizing x y with
    | zero =>
      have e : (∫ _ in x..y, r x) ≤ ∫ t in x..y, r t :=
        intervalIntegral.integral_mono_on hy intervalIntegrable_const (hc.intervalIntegrable ..)
          fun t ht => hm hx (hx.trans ht.1) ht.1
      rw [intervalIntegral.integral_const, smul_eq_mul] at e
      linarith only [h hx hy, e]
    | succ n ih =>
      have xm : x ≤ (x+y)/2 := by linarith
      have my : (x+y)/2 ≤ y := by linarith
      have e := intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable x ((x+y)/2)) (hc.intervalIntegrable _ y)
        (μ := MeasureTheory.volume)
      rw [pow_succ]
      linarith only [e, ih hx xm, ih (hx.trans xm) my]
  have t : Tendsto (fun n : ℕ => (2:ℝ)⁻¹ ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa only [zero_mul, add_zero] using ge_of_tendsto'
    ((t.mul_const ((y-x)*(r y-r x))).const_add _) main

variable {I : Type} [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}] {U : UFrame I}
  {sites : I → Type} {c : Capsule C sites} (L : Lease c)
  (hc : c.Valid U) (v : Viewport U)

/-- Upper bound and radial gate at every depth. -/
structure Roof : Prop where
  continuous : Continuous L.r
  nonneg {j} : 0 ≤ j → 0 ≤ L.r j
  mono : MonotoneOn L.r (Set.Ici 0)
  has {d} (hd : 0 < d) (j) : L.HasBox hc v d j
  radial {d d'} (hd : 0 < d) (h : d ≤ d') (j) :
    L.box hc v d j ≤ L.box hc v d' j
  cost {d} (hd : 0 < d) {x y} (hy : 0 ≤ y) (h : x ≤ y) :
    gap (L.box hc v d y) (L.box hc v d x) ≤ (y-x)*d*L.r y

namespace Roof

variable {L hc v} (h : L.Roof hc v) {d : ℝ}
include h

lemma upper_sub (hd : 0 < d) {x y} (hx : 0 ≤ x) (hy : x ≤ y) :
    rk (L.box hc v d y) - rk (L.box hc v d x) ≤ d * ∫ t in x..y, L.r t := by
  rw [← intervalIntegral.integral_const_mul]
  refine integral_upper (F := fun t => rk (L.box hc v d t))
    (continuous_const.mul h.continuous)
    (fun _ a _ b e => mul_le_mul_of_nonneg_left (h.mono a b e) hd.le) ?_ hx hy
  intro a b ha hb
  rw [Pi.mul_apply, ← mul_assoc]
  refine le_trans ?_ (h.cost hd (ha.trans hb) hb)
  exact sub_le_sub_left (rk_mono inf_le_right) _

lemma upper (hd : 0 < d) {j} (hj : 0 ≤ j) :
    rk (L.box hc v d j) ≤ d * ∫ t in (0 : ℝ)..j, L.r t := by
  simpa only [box_free (j := 0) (by simp), Snapshot.rk_bot, sub_zero]
    using h.upper_sub hd le_rfl hj

lemma paid (hd : 0 < d) {j} (hj : 0 ≤ j)
    (hl : d * (∫ t in (0 : ℝ)..j, L.r t) ≤ rk (L.box hc v d j)) :
    L.Paid hc v d j :=
  ⟨h.has hd _, (h.upper hd hj).antisymm hl⟩

lemma paid_down (hd : 0 < d) {x y} (hx : 0 ≤ x) (hy : x ≤ y)
    (hp : L.Paid hc v d y) : L.Paid hc v d x := by
  apply h.paid hd hx
  have e := h.upper_sub hd hx hy
  rw [hp.len, ← intervalIntegral.integral_add_adjacent_intervals
    (h.continuous.intervalIntegrable 0 x) (h.continuous.intervalIntegrable _ _)] at e
  linarith only [e]

end Roof
end OAI.NumberTheory.Langlands.LatticeModifications.Lease
