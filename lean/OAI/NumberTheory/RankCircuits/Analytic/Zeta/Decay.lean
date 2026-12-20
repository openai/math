module

public import OAI.NumberTheory.RankCircuits.Analytic.Zeta.Peel

/-! Dyadic decay bounds. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.Zeta


open Real Set Filter

variable {K : Type*} [Field K] [NumberField K]
variable (w : Spectrum K)

namespace Spectrum

def h := 1 + ‖w.z‖
def mass := 1 / (‖w.z‖ * ‖1-w.z‖)

lemma h_one : 1 ≤ w.h := by unfold h; simp
lemma h_pos : 0 < w.h := lt_of_lt_of_le zero_lt_one w.h_one

variable [IsGalois ℚ K]

lemma one_sub_ne : 1 - w.z ≠ 0 :=
  sub_ne_zero.mpr (fun e ↦ (by simpa [← e] using w.strip.2))

lemma mass_pos : 0 < w.mass :=
  one_div_pos.mpr (mul_pos (norm_pos_iff.mpr w.ne) (norm_pos_iff.mpr w.one_sub_ne))

end Spectrum

variable (K) [IsGalois ℚ K]

lemma mass_bound : ∃ B : ℝ, 0 < B ∧ ∀ w : Spectrum K, w.mass * w.h ^ 2 ≤ B := by
  obtain ⟨B,hB⟩ := ((spectrum_finite K 1).image (fun w ↦ w.mass * w.h ^ 2)).bddAbove
  refine ⟨max B 8, by cash, fun w ↦ ?_⟩
  by_cases hw : ‖w.z‖ ≤ 2^1
  · exact (hB ⟨w,hw,rfl⟩).trans (le_max_left ..)
  apply le_sup_of_le_right
  rw [Spectrum.mass, one_div, inv_mul_le_iff₀ (by have := w.ne; have := w.one_sub_ne; positivity)]
  have ht := norm_sub_norm_le w.z 1
  rw [norm_sub_rev, norm_one] at ht
  cash unfold [Spectrum.h]

private lemma gap {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    a ≤ 4 * (1 - (2:ℝ)^(-a)) := by
  rw [rpow_neg (by norm_num)]
  have h₁ : (2:ℝ)^a ≤ 2 := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) ha').trans
    (rpow_one _).le
  have h₂ : log 2 * a + 1 ≤ (2:ℝ)^a := by
    rw [rpow_def_of_pos (by norm_num)]
    exact add_one_le_exp _
  have h₃ : a * 2^a ≤ 4 * (2^a - 1) := by cash [Real.log_two_gt_d9]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^a)
  rwa [mul_assoc, sub_mul, one_mul, inv_mul_cancel₀ (by positivity)]

lemma weighted_mass :
    ∃ D : ℝ, 0 < D ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
      ∀ S : Finset (Spectrum K), ∑ w ∈ S, w.mass * w.h ^ (1-a) ≤ D / a^2 := by
  obtain ⟨B,hB,hb⟩ := mass_bound K
  obtain ⟨C,hC,hc⟩ := packet_card K
  let F := 4 * C * B
  have hF : 0 < F := by unfold F; positivity
  refine ⟨F * 16, by positivity, fun a ha ha' S ↦ ?_⟩
  let r := (2:ℝ)^(-a)
  have hr : 0 < r := by unfold r; positivity
  have hg : a ≤ 4*(1-r) := gap ha ha'
  have block (n : ℕ) (T : Finset (Spectrum K)) (lo : ∀ w ∈ T, 2^n ≤ w.h)
      (hi : ∀ w ∈ T, w.h < 2^(n+1)) :
      ∑ w ∈ T, w.mass * w.h ^ (1-a) ≤ F * ((n+1 : ℝ)*r^n) := by
    have hT : T ⊆ packet K (n+1) :=
      fun w hw ↦ mem_packet.mpr (by cash [hi w hw] unfold [Spectrum.h])
    have hcard := (Nat.cast_le.mpr (Finset.card_le_card hT)).trans (hc (n+1))
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^n)
    rw [Finset.sum_mul]
    calc
      _ ≤ ∑ _w ∈ T, B * r^n := by
        refine Finset.sum_le_sum fun w hw ↦ ?_
        have hrw : w.h ^ (-a) ≤ r^n := by
          rw [show r^n = ((2:ℝ)^n)^(-a) by
            rw [← rpow_natCast_mul (by norm_num), mul_comm, rpow_mul_natCast (by norm_num)]]
          exact rpow_le_rpow_of_nonpos (by positivity) (lo w hw) (by cash)
        rw [sub_eq_add_neg, rpow_add w.h_pos, rpow_one]
        cash only [hb w, lo w hw, hrw, w.mass_pos, hr, show 0 < w.h ^ (-a) from rpow_pos_of_pos w.h_pos _]
      _ = (T.card:ℝ) * (B * r^n) := by simp
      _ ≤ _ := by
        have hh : (T.card:ℝ) ≤ 4*C*(n+1)*2^n := by cash only [hcard,hC] unfold [bill]
        exact (mul_le_mul_of_nonneg_right hh (by positivity)).trans (by cash unfold [F])
  have blocks (n : ℕ) (T : Finset (Spectrum K)) (hi : ∀ w ∈ T, w.h < 2^n) :
      ∑ w ∈ T, w.mass * w.h ^ (1-a) ≤ F * ∑ j ∈ Finset.range n, (j+1 : ℝ)*r^j := by
    induction n generalizing T with
    | zero =>
      have : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun w hw ↦
        (hi w hw).not_ge (by simpa using w.h_one)
      simp [this]
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add,
        ← Finset.sum_filter_add_sum_filter_not T (fun w ↦ w.h < 2^n)]
      exact add_le_add (ih _ fun _ hw ↦ (Finset.mem_filter.mp hw).2)
        (block _ _ (fun _ hw ↦ not_lt.mp (Finset.mem_filter.mp hw).2)
          (fun w hw ↦ hi w (Finset.mem_filter.mp hw).1))
  obtain ⟨n,hn⟩ : ∃ n : ℕ, ∀ w ∈ S, w.h < 2^n :=
    (S.eventually_all.mpr fun w _ ↦
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).eventually (eventually_gt_atTop w.h)).exists
  have hs : HasSum (fun j : ℕ ↦ (j+1 : ℝ) * r^j) (1/(1-r)^2) := by
    simpa using hasSum_choose_mul_geometric_of_norm_lt_one 1 (by cash : ‖r‖ < 1)
  refine (blocks n S hn).trans ?_
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ hF.le
  refine (hs.summable.sum_le_tsum _ (fun _ _ ↦ by positivity)).trans ?_
  rw [hs.tsum_eq, div_le_div_iff₀ (by cash [1-r]) (by positivity)]
  cash

lemma summable_weighted_mass {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    Summable (fun w : Spectrum K ↦ w.mass * w.h ^ (1-a)) :=
  let ⟨_,_,h⟩ := weighted_mass K
  summable_of_sum_le (fun w ↦ mul_nonneg w.mass_pos.le (rpow_nonneg w.h_pos.le _)) (h a ha ha')

lemma summable_mass : Summable (Spectrum.mass (K := K)) := by
  simpa using summable_weighted_mass K zero_lt_one le_rfl

lemma summable_sqrt : Summable (fun w : Spectrum K ↦ w.mass * √w.h) := by
  simp only [Real.sqrt_eq_rpow]
  rw [show (1:ℝ)/2 = 1-1/2 from by norm_num]
  exact summable_weighted_mass K (by norm_num) (by norm_num)

end OAI.NumberTheory.RankCircuits.Zeta
