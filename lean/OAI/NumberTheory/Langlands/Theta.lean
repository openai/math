module

public import OAI.NumberTheory.Langlands.LatticeModifications.Normalization
public import OAI.NumberTheory.Langlands.Witt.Untilt
public import OAI.NumberTheory.Langlands.Witt.WBBasic

/-!
# Bounded Witt vectors modulo a tag

Meromorphic tag evaluation with its norm bound.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands
open _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "B" => WB p K

public lemma Witt.WB.isLocalization {a : unitBall K} (ha : a ≠ 0) (h : ‖a‖ < 1) :
    IsLocalization.Away (WittVector.teichmuller p a) B := by
  have hu : IsUnit (WB.of (WittVector.teichmuller p a)) := by
    rw [WB.of_teichmuller]
    exact IsUnit.map _ (isUnit_iff_ne_zero.mpr (fun e => ha (Subtype.ext e)))
  refine IsLocalization.Away.mk _ hu ?_ ?_
  · intro x
    have ht : Filter.Tendsto (fun n : ℕ => ‖x‖ * ‖a‖ ^ n) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) h).const_mul ‖x‖
    obtain ⟨n,hn⟩ := (ht.eventually_le_const zero_lt_one).exists
    have : ‖x * WB.of (WittVector.teichmuller p a)^n‖ ≤ 1 := by
      rw [norm_mul, norm_pow, WB.of_teichmuller, norm_teich]; exact hn
    obtain ⟨y,hy⟩ := (norm_le_one_iff _).mp this
    exact ⟨n,y,hy.symm⟩
  · intro x y hxy
    exact ⟨0, by rw [WB.of_injective hxy]⟩


namespace LatticeModifications.Tag
variable [CompleteSpace K] (t : Tag p K)

local notation "L" => Untilt t.primitive

private theorem theta_aux :
    ∃ f : B →+* L, ∀ x, f (WB.of x) = (Untilt.eval t.primitive x : L) := by
  obtain ⟨a₀,h₀,h₁⟩ := NormedField.exists_norm_lt K zero_lt_one
  let a : unitBall K := ⟨a₀,h₁.le⟩
  have ha : 0 < ‖a‖ := h₀
  have := WB.isLocalization (p := p) (norm_pos_iff.mp ha) h₁
  let g : A →+* L := (unitBall L).subtype.comp (Untilt.eval t.primitive)
  have h : IsUnit (g (WittVector.teichmuller p a)) := by
    rw [isUnit_iff_ne_zero, ← norm_pos_iff]
    change 0 < ‖Untilt.eval t.primitive _‖
    rwa [Untilt.norm_eval_teichmuller]
  exact ⟨IsLocalization.Away.lift _ h, IsLocalization.Away.lift_eq _ h⟩

public section

def theta : B →+* L := (theta_aux t).choose

lemma theta_of (x : A) :
    t.theta (WB.of x) = (Untilt.eval t.primitive x : L) := (theta_aux t).choose_spec _

@[simp] lemma theta_alpha : t.theta (WB.of t.α) = 0 := by
  rw [theta_of, Untilt.eval_self]; rfl

@[simp] lemma norm_theta_teich (x : K) : ‖t.theta (WB.teich p x)‖ = ‖x‖ := by
  have hi (y : unitBall K) : ‖t.theta (WB.teich p (y : K))‖ = ‖y‖ := by
    rw [← WB.of_teichmuller, theta_of]
    exact Untilt.norm_eval_teichmuller t.primitive y
  by_cases hx : ‖x‖ ≤ 1
  · exact hi ⟨x,hx⟩
  push Not at hx
  have h0 := norm_pos_iff.mp (zero_lt_one.trans hx)
  have hinv : ‖x⁻¹‖ ≤ 1 := by rw [norm_inv]; exact inv_le_one_of_one_le₀ hx.le
  apply mul_right_cancel₀ (norm_ne_zero_iff.mpr (inv_ne_zero h0))
  rw [← norm_mul x, mul_inv_cancel₀ h0, norm_one,
    ← show _ = ‖x⁻¹‖ from hi ⟨x⁻¹,hinv⟩, ← norm_mul, ← map_mul, ← map_mul]
  change ‖t.theta (WB.teich p (x*x⁻¹))‖ = 1
  simp [h0]

lemma norm_theta_le (x : B) : ‖t.theta x‖ ≤ ‖x‖ := by
  obtain rfl | hx := eq_or_ne x 0
  · simp
  by_contra! h
  obtain ⟨a,ha⟩ := NormedField.exists_one_lt_norm K
  have ha0 := zero_lt_one.trans ha
  have hx0 := norm_pos_iff.mpr hx
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖a‖ ((one_lt_div hx0).mpr h)
  rw [div_pow, lt_div_iff₀ (pow_pos hx0 _)] at hn
  obtain ⟨m,h₁,h₂⟩ := exists_mem_Ico_zpow (pow_pos hx0 n) ha
  let b := (a^(m+1))⁻¹
  have hb : ‖b‖ = (‖a‖^(m+1))⁻¹ := by simp [b]
  have hp : 0 < ‖a‖^(m+1) := zpow_pos ha0 _
  obtain ⟨y,hy⟩ := (WB.norm_le_one_iff (x^n * WB.teich p b)).mp (by
    rw [norm_mul, norm_pow, WB.norm_teich, hb, mul_inv_le_iff₀ hp, one_mul]; exact h₂.le)
  have : ‖t.theta (WB.of y)‖ ≤ 1 := by rw [theta_of]; exact (Untilt.eval _ y).2
  rw [hy, map_mul, map_pow, norm_mul, norm_pow, norm_theta_teich, hb,
    mul_inv_le_iff₀ hp, one_mul, zpow_add₀ ha0.ne', zpow_one, mul_comm] at this
  exact hn.not_ge (this.trans (mul_le_mul_of_nonneg_left h₁ ha0.le))

lemma theta_eq_zero (x : B) : t.theta x = 0 ↔ WB.of t.α ∣ x := by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨a,h⟩ := NormedField.exists_lt_norm K ‖x‖
    have hp := (norm_nonneg x).trans_lt h
    obtain ⟨y,hy⟩ := (WB.norm_le_one_iff (x * WB.teich p a⁻¹)).mp (by
      rw [norm_mul, WB.norm_teich, norm_inv, mul_inv_le_iff₀ hp, one_mul]; exact h.le)
    have hz : Untilt.eval t.primitive y = 0 := Subtype.ext (by
      change _ = (0 : L)
      rw [← theta_of, hy, map_mul, hx, zero_mul])
    obtain ⟨z,rfl⟩ := (Untilt.eval_eq_zero _ _).mp hz
    exact ⟨WB.of z * WB.teich p a, by
      rw [← mul_assoc, ← map_mul, hy, mul_assoc, ← map_mul,
        inv_mul_cancel₀ (norm_pos_iff.mp hp), map_one, mul_one]⟩
  · rintro ⟨y,rfl⟩
    rw [map_mul, theta_alpha, zero_mul]

lemma theta_range (x : L) : (∃ y : A, t.theta (WB.of y) = x) ↔ ‖x‖ ≤ 1 := by
  simp_rw [theta_of]
  constructor
  · rintro ⟨y,rfl⟩
    exact (Untilt.eval _ y).2
  · intro h
    obtain ⟨y,hy⟩ := Untilt.eval_surjective t.primitive ⟨x,h⟩
    exact ⟨y, congrArg Subtype.val hy⟩

lemma theta_surjective : Function.Surjective t.theta := by
  intro x
  obtain ⟨a,h⟩ := NormedField.exists_lt_norm K ‖x‖
  have hp := (norm_nonneg x).trans_lt h
  obtain ⟨y,hy⟩ := (t.theta_range (x / t.theta (WB.teich p a))).mpr (by
    rw [norm_div, norm_theta_teich, div_le_one hp]; exact h.le)
  have hne : t.theta (WB.teich p a) ≠ 0 := by
    rwa [← norm_pos_iff, norm_theta_teich]
  exact ⟨WB.of y * WB.teich p a, by rw [map_mul, hy, div_mul_cancel₀ _ hne]⟩

end
end LatticeModifications.Tag
end OAI.NumberTheory.Langlands
