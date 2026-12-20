module

public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Supply
public import OAI.NumberTheory.RankCircuits.Sharp.Payload.Residue
public import OAI.NumberTheory.RankCircuits.Sharp.Layout

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload

open Real Module NumberField Filter Function

variable {K : Type} [Field K]


/-- Price for all deep bits. -/
def deep (H g : ℝ) (L : ℕ) := H * (g + log L)

/-- Base log width of the booster. -/
def span (A H g : ℝ) (L : ℕ) := 100 * (A * L * deep H g L)

/-- Parameter stack (ordered by allowed dependence). -/
structure Stage (K : Type) [Field K] [NumberField K] where
  A : ℝ
  hA : 1 ≤ A
  C : ℝ
  hC : 1000000 * A * A ≤ C
  -- Now field-dependent
  ϖ : 𝓞 K
  B : ℝ
  hB : 1 ≤ B
  H : ℝ
  high : 1000 ≤ H
  highA : A ≤ H
  highB : B ≤ H
  highD : dim K ≤ H
  highRad : HR.rad K ≤ H
  highTint : ∀ σ : Arch K, ‖σ ϖ‖ ≤ H
  highN : Fintype.card (Chip (.wide (K := K))) ≤ H
  -- Now scale choices
  soft : Bool
  m : ℕ
  L : ℕ
  a : ℝ
  scale : Scale m L a
  g : ℝ
  hg : C ≤ g
  -- Width, drawn from a bounded interval
  W : ℝ
  lo : span A H g L ≤ W
  hi : W ≤ 2 * span A H g L


/-- Absorb a multiplicative factor into the exponent (with coarse margins). -/
lemma soak {c x y : ℝ} (h : c ≤ y-x+1) : c * exp x ≤ exp y := by
  rw [← le_div_iff₀ (exp_pos _), ← exp_sub]
  exact h.trans (add_one_le_exp _)

lemma soak_one {c x : ℝ} (h : c ≤ 0-x+1) : c * exp x ≤ 1 := by
  simpa using soak h

lemma ln2_up : log 2 ≤ 1 :=
  (log_le_iff_le_exp (by norm_num)).mpr (by linarith [add_one_le_exp (1:ℝ)])

lemma ln2_dn : 1/2 ≤ log 2 := by
  linarith [Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)]

lemma exp_bits (n : ℕ) : exp (n * log 2) = (2:ℝ)^n := by
  rw [exp_nat_mul, exp_log (by norm_num)]

namespace Stage

variable [NumberField K] (s : Stage K)

def M := s.A * s.L
def P := deep s.H s.g s.L
def R := s.M * s.P
/-- Token cap per row. -/
def tokens := 1000 * s.H * s.R

lemma largeC : 1000000 * s.A ≤ s.C :=
  (le_mul_of_one_le_right (by linarith [s.hA]) s.hA).trans s.hC

lemma huge : 1000000 ≤ s.g := by linarith [s.hA, s.largeC, s.hg]
lemma g0 : 0 < s.g := by linarith [s.huge]
lemma H0 : 0 < s.H := by linarith [s.high]
lemma C0 : 0 < s.C := by linarith [s.largeC, s.hA]
lemma A0 : 0 < s.A := by linarith [s.hA]
lemma a0 : 0 < s.a := s.scale.freq
lemma lpos : 0 < s.L := s.scale.pos.trans_le s.scale.lower
lemma hL : 1 ≤ (s.L : ℝ) := by exact_mod_cast s.lpos
lemma mL : (s.m : ℝ) ≤ s.L := by exact_mod_cast s.scale.lower
lemma log0 : 0 ≤ log s.L := log_nonneg s.hL

lemma hM : 1 ≤ s.M := one_le_mul_of_one_le_of_one_le s.hA s.hL

lemma price : s.H * s.g ≤ s.P :=
  mul_le_mul_of_nonneg_left (le_add_of_nonneg_right s.log0) s.H0.le

lemma gP : 1000 * s.g ≤ s.P :=
  (mul_le_mul_of_nonneg_right s.high s.g0.le).trans s.price

lemma HP : s.H ≤ s.P :=
  (le_mul_of_one_le_right s.H0.le (by linarith [s.huge])).trans s.price

lemma P0 : 0 < s.P := s.H0.trans_le s.HP
lemma PR : s.P ≤ s.R := le_mul_of_one_le_left s.P0.le s.hM
lemma HR_le : s.H ≤ s.R := s.HP.trans s.PR
lemma highR : 1000 ≤ s.R := s.high.trans s.HR_le
lemma R0 : 0 < s.R := s.P0.trans_le s.PR

lemma wide : 100 * s.R ≤ s.W := s.lo
lemma narrow : s.W ≤ 200 * s.R :=
  s.hi.trans_eq (by change 2 * (100 * s.R) = _; ring)

lemma tokens_bound : s.tokens ≤ s.L * exp s.P := by
  have hh := s.H0
  have ha := s.A0
  have hp := s.P0
  have h₁ : 4000 * s.H ≤ exp (s.P/4) := by
    apply le_trans _ (add_one_le_exp _)
    have := (mul_le_mul_of_nonneg_left s.huge hh.le).trans s.price
    linarith
  have h₂ : s.A ≤ exp (s.P/4) := by linarith [s.highA]
  have h₃ : s.P/4 ≤ exp (s.P/2) := by linarith [add_one_le_exp (s.P/2)]
  calc
    s.tokens = s.L * ((4000 * s.H) * s.A * (s.P/4)) := by unfold tokens R M; ring
    _ ≤ s.L * (exp (s.P/4) * exp (s.P/4) * exp (s.P/2)) := by gcongr
    _ = _ := by rw [← exp_add, ← exp_add]; ring_nf

end Stage

end OAI.NumberTheory.RankCircuits.Sharp.Encoder.Payload
