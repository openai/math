module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Tower
public import OAI.NumberTheory.RankCircuits.LT.Kernel.Carpet

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped ENNReal Pointwise

/-- Geometric weights on an enlarged tower are integrable and majorize
the constant one after periodization. -/
private lemma majorant (hs : 0 < s) :
    ∃ F : G → ℝ≥0∞, Measurable F ∧ (∫⁻ x, F x ∂Measure.haar) < ∞ ∧
      ∀ x, 1 ≤ ∑' γ, F (wall K s γ * x) := by
  obtain ⟨C,hC,rep⟩ := tower K hs
  let D := (upper '' Ade.box K) * C
  have hD : IsCompact D := (Ade.box_compact.image continuous_upper).mul hC
  let q := ENNReal.ofReal (Real.exp s)⁻¹
  have hq : q < 1 := ENNReal.ofReal_lt_one.mpr
    (inv_lt_one_of_one_lt₀ (Real.one_lt_exp_iff.mpr hs))
  let a := Ade.dial K s
  let I (n : ℕ) := D.indicator (fun _ => q ^ n)
  let f (n : ℕ) x := I n ((diagA (a^n))⁻¹ * x)
  have mf n : Measurable (f n) :=
    (measurable_const.indicator hD.measurableSet).comp
      (measurable_const.mul measurable_id')
  let F x := ∑' n, f n x
  refine ⟨F, Measurable.tsum mf, ?_, fun x => ?_⟩
  · have mass n : (∫⁻ x, f n x ∂Measure.haar) = q ^ n * Measure.haar D :=
      (lintegral_mul_left_eq_self (I n) _).trans
        (lintegral_indicator_const hD.measurableSet _)
    unfold F
    rw [lintegral_tsum (fun n => (mf n).aemeasurable)]
    simp_rw [mass]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hq))
      hD.measure_lt_top
  obtain ⟨γ,n,c,hc,e⟩ := rep x
  let M := ⌈Real.exp s ^ n⌉₊
  let lift (i : Fin M) : Latch K := (upper (i.val : K), 1) * γ⁻¹
  have inj : Function.Injective lift := by
    intro i j h
    exact Fin.ext (Nat.cast_injective
      (show (i.val : K) = j.val by
        simpa using congrArg (fun p : Latch K => p.1.b) (mul_right_cancel h)))
  calc
    1 ≤ M * q ^ n := by
      have h : 1 ≤ (M : ℝ) * (Real.exp s)⁻¹ ^ n := by
        rw [inv_pow, ← div_eq_mul_inv, one_le_div (by positivity)]
        exact Nat.le_ceil _
      have r := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_pow (by positivity)] at r
      exact r
    _ = ∑' _ : Fin M, q ^ n := by simp
    _ ≤ ∑' i, F (wall K s (lift i) * x) := ENNReal.tsum_le_tsum fun i => by
      refine le_trans ?_ (ENNReal.le_tsum n)
      unfold f I
      rw [Set.indicator_of_mem]
      dsimp only [lift]
      rw [e, map_mul, wall_main, map_upper, map_inv]
      simp only [mul_assoc, inv_mul_cancel_left]
      rw [← mul_assoc _ _ c, through, mul_assoc _ _ c, inv_mul_cancel_left]
      exact Set.mul_mem_mul
        ⟨_, rear_box K n i.val (Nat.lt_ceil.mp i.isLt).le, rfl⟩ hc
    _ ≤ _ := ENNReal.tsum_comp_le_tsum_of_injective inj (fun δ => F (wall K s δ * x))

theorem groundFloor : GroundFloor := by
  constructor
  intro K _ _ s hs
  refine {
    toRoomSpec := room_spec K ?_
    discrete := wall_discrete hs
    injective := wall_injective K hs
    siegel := tower K hs
    depart := dial_depart hs }
  have := countableLatch K
  obtain ⟨c⟩ := Carpet.exists_carpet (wall K s) (fun _ => wall_discrete hs)
  refine ⟨c.area Measure.haar, {
    light := ⟨?_⟩
    openPos := c.positive _
    unfolds := fun hc h => c.unfolds _ hc.measurable (hc.integrable_of_hasCompactSupport h)
    right := fun hc hp _ => c.right _ hc.measurable hp }⟩
  obtain ⟨F,hF,h,dom⟩ := majorant (K := K) hs
  rw [← c.unfold_nonneg _ hF] at h
  have := lt_of_le_of_lt (lintegral_mono dom) h
  simpa using this

end OAI.NumberTheory.RankCircuits.LT.Kernel
