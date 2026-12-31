module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pin.Cast
public import OAI.NumberTheory.Langlands.LatticeModifications.Kinematics

/-!
# Band requests and clearance
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pin
open Real FieldSetup Filter

section
variable {Leg : Type} {c : ClockData Leg} {t : c.Color}
  {i : c.Osc} {z : c.Osc → ℝ} {g j r : ℝ}

theorem clock_pos (c : ClockData Leg) (t : c.Color) (i : c.Osc) :
    0 < clock c t i := exp_pos _

local notation "J" => request c t z g i j r

lemma request_lo : (J).lo = clock c t i * exp (-j) := rfl
lemma request_hi : (J).hi = (J).lo * (1+r) := rfl
lemma request_depth : (J).depth = z i + g := rfl
lemma request_lo_pos : 0 < (J).lo := mul_pos (clock_pos ..) (exp_pos _)

lemma request_open (hr : 0 < r) (hz : 0 < z i + g) : (J).Open :=
  ⟨request_lo_pos, lt_mul_of_one_lt_right request_lo_pos ((lt_add_iff_pos_right _).2 hr), hz⟩

lemma request_lo_le (hj : 0 ≤ j) : (J).lo ≤ clock c t i :=
  mul_le_of_le_one_right (clock_pos ..).le (exp_le_one_iff.mpr (neg_nonpos.mpr hj))

lemma request_width : (J).width = (J).lo * r := by
  rw [width, request_hi]
  ring

lemma request_power : (J).power = (J).lo^2 * r * (1+r/2) := by
  rw [power, request_hi]
  ring

variable [Fintype Leg]

lemma clock_bounds {B : ℝ} (hb : ‖t‖ ≤ B) (i : c.Osc) :
    clock c t i ∈ Set.Icc (1 / exp B) (exp B) := by
  have h := (norm_le_pi_norm t (c.onset i.1)).trans hb
  rw [Real.norm_eq_abs, abs_le] at h
  rw [one_div, ← exp_neg]
  exact ⟨exp_le_exp.mpr h.1,exp_le_exp.mpr h.2⟩

end

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

lemma onset_lt_stop {t : S.clock.Color} (ht : S.clock.Basic t) (i) :
    t (S.clock.onset i) < stop S t i := by
  cases i with
  | inl i =>
    exact ht.mono _ (show (1 : Fin 5) < 2 by decide)
  | inr i =>
    exact ht.mono _ (show (0 : Fin 2) < 1 by decide)

lemma stop_continuous (i : S.clock.Panel) : Continuous (stop S · i) := by
  cases i <;> exact continuous_apply _

lemma request_slot {t : S.clock.Color} {i : S.clock.Osc} {r z g j}
    (hr : 1+r ≤ exp (stop S t i.1 - t (S.clock.onset i.1))) :
    Slot S (request S.clock t z g i j r) t i.1 j := by
  have e : exp (t (S.clock.onset i.1) - j) =
      (request S.clock t z g i j r).lo := exp_add _ _
  refine ⟨e,?_⟩
  rw [request_hi, ← e]
  grw [hr]
  rw [← exp_add]
  exact exp_le_exp.mpr (by linarith)

lemma exists_request_slot {T : Set S.clock.Color} (hk : IsCompact T)
    (ht : ∀ t ∈ T, S.clock.Basic t) :
    ∃ width ∈ Set.Ioc (0 : ℝ) 1,
      ∀ t ∈ T, ∀ z g i j r, r ≤ width →
      Slot S (request S.clock t z g i j r) t i.1 j := by
  have h : ∀ᶠ w : ℝ in nhds 0, ∀ i t, t ∈ T →
      1+w ≤ exp (stop S t i - t (S.clock.onset i)) := by
    rw [eventually_all]
    intro i
    rcases T.eq_empty_or_nonempty with rfl|hT
    · simp
    obtain ⟨t,tT,h⟩ := hk.exists_isMinOn hT
      (((stop_continuous i).sub (continuous_apply (S.clock.onset i))).continuousOn)
    have gt := one_lt_exp_iff.mpr (sub_pos.mpr (onset_lt_stop (ht t tT) i))
    filter_upwards [ge_mem_nhds (sub_pos.mpr gt)] with w hw y hy
    exact (le_sub_iff_add_le'.mp hw).trans (exp_le_exp.mpr (h hy))
  obtain ⟨w,hw,h⟩ := (Eventually.and
    (Ioc_mem_nhdsGT (zero_lt_one' ℝ)) (h.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨w,hw,fun _ hy _ _ _ _ _ hr => request_slot ((by gcongr : 1+_ ≤ 1+w).trans (h _ _ hy))⟩
end OAI.NumberTheory.Langlands.LatticeModifications.Pin
