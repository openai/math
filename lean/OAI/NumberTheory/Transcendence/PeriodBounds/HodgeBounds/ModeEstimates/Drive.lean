module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates.DimensionBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.ModesProof
import OAI.NumberTheory.Transcendence.VolumeComparison.JointSampling.Trip
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.DigitCalibration


public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates

open VolumeComparison Filter

theorem crew_page {f : Filter ℕ} {k A : ℝ} (hk : 1 ≤ k) (n : ℕ) {X : Type} [Finite X] [Nonempty X]
    (h : Real.log (Nat.card X) ≤ A * Real.log k) :
    Crew VolumeComparison.tick f k (signal k n) A (pageReg Nat.succ n X) := by
  rw [JointSampling.crew_iff hk]
  refine .of_forall fun b => ?_
  rw [pageReg, card_rowReg, Nat.cast_pow, Real.log_pow]
  refine le_trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (le_of_eq ?_)
  unfold pageLen
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  ring

lemma card_modes (k η : ℝ) (n : ℕ) {ι : Type} (B : ι → ℕ) (i : ι) :
    Fintype.card (modes k η n B i) = 2 * count k η n B i := by
  change Fintype.card (Bool × Fin _) = _
  rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]

theorem crew_modes {f : Filter ℕ} {k : ℝ} (hk : 2 ≤ k) (η : ℝ) (n : ℕ) :
    Crew VolumeComparison.tick f k (signal k n) 1 (modes k η n Nat.succ) := by
  have h : Real.log (Nat.card Bool) ≤ 1 * Real.log k := by
    rw [Nat.card_eq_fintype_card, Fintype.card_bool, Nat.cast_ofNat, one_mul]
    exact Real.log_le_log (by norm_num) hk
  refine (crew_page (one_le_two.trans hk) n h).of_card (.of_forall fun b => ?_)
  rw [card_modes, pageReg, card_rowReg, Nat.card_eq_fintype_card, Fintype.card_bool]
  calc
    _ ≤ 2 * (b+1) := Nat.mul_le_mul_left 2
      ((Lift.tones_le ..).trans (max_le le_rfl b.succ_pos))
    _ ≤ 2^(b+1) := by rw [pow_succ']; exact Nat.mul_le_mul_left 2 Nat.lt_two_pow_self
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_left _ (by positivity))

theorem powered_modes (k η : ℝ) (n : ℕ) {ι : Type} (B : ι → ℕ) : Powered 2 (modes k η n B) := by
  intro i
  obtain ⟨j, hj⟩ := Lift.tones_power k η n (B i)
  exact ⟨j+1, by rw [card_modes, count, hj, pow_succ']⟩

variable {k η : ℝ} (hk : 1 < k) (he : 0 < η)

include hk he

lemma tones_bound (n : ℕ) :
    ∀ᶠ B : ℕ in atTop, (√(B : ℝ))⁻¹ * Lift.tones k η n B ∈
      Set.Ico (η * (signal k n / k)) (2*η * (signal k n / k)) := by
  have k_pos := zero_lt_one.trans hk
  have s_eq : signal k n / k = (√2)^n * √(Real.log k) := by
    rw [signal, mul_right_comm, mul_div_cancel_right₀ _ k_pos.ne']
  filter_upwards [(Lift.tones_schedule _ _ hk he n).bound] with B h
  rw [Lift.lambda_eq, div_mul_eq_mul_div, le_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)] at h
  rw [s_eq, Set.mem_Ico, mul_comm ((√2)^n), ← mul_assoc η, mul_assoc 2, ← mul_assoc η, ← mul_assoc 2]
  exact h

theorem tones_step (n : ℕ) :
    ∀ᶠ b in atTop, VolumeComparison.tick b * count k η n Nat.succ b ∈
      Set.Ico (η * (signal k n / k)) (2*η * (signal k n / k)) :=
  (tendsto_add_atTop_nat 1).eventually (tones_bound hk he n)

omit hk he in
theorem fuel_top (F : ThermalInput) : Tendsto F.B F.b.U atTop := by
  change Tendsto F.B F.C.mood.U atTop
  have h : Tendsto (fun i => 2^0 * F.B i) F.C.mood.U atTop := (F.sites 0).large
  simpa only [pow_zero, one_mul] using h

theorem tones_fuel (n : ℕ) (F : ThermalInput) :
    ∀ᶠ i in F.b.U, F.b.step i * count k η n F.B i ∈
      Set.Ico (η * (signal k n / k)) (2*η * (signal k n / k)) := by
  filter_upwards [(fuel_top F).eventually (tones_bound hk he n)] with i hi
  rwa [F.step]

theorem count_top (n : ℕ) (F : ThermalInput) :
    Tendsto (fun i => (count k η n F.B i : ℝ)) F.b.U atTop :=
  tendsto_natCast_atTop_atTop.comp <|
    (Lift.tones_schedule _ _ hk he n).top.comp (fuel_top F)

theorem fuelDecay (n : ℕ) (F : ThermalInput) (W : ℝ) {N : ℝ} (hN : 0 < N) :
    ∃ c, 0 < c ∧ ∀ᶠ i in F.b.U, W - count k η n F.B i / N ≤ -c / F.b.t i := by
  have k_pos := zero_lt_one.trans hk
  have R_pos := signal_pos hk n
  obtain ⟨c₀, h₀⟩ := F.lower
  let c := max c₀ 1
  have hc : 0 < c := zero_lt_one.trans_le (le_max_right _ _)
  refine ⟨η * (signal k n / k) / (2*N*c), by positivity, ?_⟩
  filter_upwards [tones_fuel hk he n F, (count_top hk he n F).eventually
    (eventually_ge_atTop (2*W*N))] with i hi hw
  have ht := F.b.t_pos i
  have h := hi.1.trans (mul_le_mul_of_nonneg_right ((h₀ i).trans
    (mul_le_mul_of_nonneg_right (le_max_left c₀ 1 : c₀ ≤ c) ht.le)) (Nat.cast_nonneg _))
  calc
    _ ≤ -((count k η n F.B i : ℝ) / (2*N)) := by
      field_simp
      linarith only [hw]
    _ = -(c * F.b.t i * count k η n F.B i / (2*N*c)) / F.b.t i := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right
      (neg_le_neg <| div_le_div_of_nonneg_right h (by positivity)) ht.le

private lemma grow (n : ℕ) {J N W t step : ℝ} (hN : 0 ≤ N) (hJ : 0 ≤ J)
    (ht : 0 ≤ t) (hs : t ≤ J * step) {d : ℕ}
    (hw : W ≤ d) (hd : step * d ≤ 2 * η * (signal k n / k)) :
    t * (N*d + W) ≤ rad J N k η n := by
  have k_pos := zero_lt_one.trans hk
  have R_pos := signal_pos hk n
  calc
    _ ≤ t * ((N+1)*d) := by
      rw [add_mul, one_mul]
      gcongr
    _ ≤ (J*step) * ((N+1)*d) := by gcongr
    _ = J*(N+1) * (step*d) := by ring
    _ ≤ J*(N+1) * (2 * η * (signal k n / k)) := by gcongr
    _ = 2 * (J*(N+1) * (η / k) * signal k n) := by ring
    _ ≤ (8 / √2) * (J*(N+1) * (η / k) * signal k n) :=
      mul_le_mul_of_nonneg_right (by
        rw [le_div_iff₀ (by positivity)]
        have : √2 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
        linarith) (by positivity)
    _ = _ := by rw [rad, uMac]; ring

theorem fuelGrowth (n : ℕ) (F : ThermalInput) (W : ℝ)
    {N J : ℝ} (hN : 0 ≤ N) (hJ : 0 ≤ J) (hF : At F J) :
    ∀ᶠ i in F.b.U, N * count k η n F.B i + W ≤ rad J N k η n / F.b.t i := by
  filter_upwards [hF, (count_top hk he n F).eventually (eventually_ge_atTop W),
    tones_fuel hk he n F] with i hi hw hd
  exact (le_div_iff₀' (F.b.t_pos i)).mpr (grow hk he n hN hJ (F.b.t_pos i).le hi hw hd.2.le)

theorem tickGrowth (n : ℕ) (W : ℝ) {N : ℝ} (hN : 0 ≤ N) :
    ∀ᶠ b in atTop, VolumeComparison.tick b * (N * count k η n Nat.succ b + W) ≤ rad 1 N k η n := by
  have ht : Tendsto (fun b => (count k η n Nat.succ b : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp <|
      (Lift.tones_schedule _ _ hk he n).top.comp (tendsto_add_atTop_nat 1)
  filter_upwards [ht.eventually (eventually_ge_atTop W), tones_step hk he n]
    with b hw hd using
      grow hk he n hN zero_le_one (tick_pos b).le (one_mul _).symm.le hw hd.2.le

omit hk he

theorem rad_raw (J N : ℝ) {k : ℝ} (hk : 1 < k) (η : ℝ) (n : ℕ) :
    rad J N k η n / (√2)^n = (8 / √2 * J * (N+1)) * η * √(Real.log k) := by
  have : 0 < k := zero_lt_one.trans hk
  rw [rad, uMac, signal]
  field_simp

theorem choir : Choir :=
  ⟨crew_page, crew_modes, powered_modes, tones_step, rad_raw⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ModeEstimates
