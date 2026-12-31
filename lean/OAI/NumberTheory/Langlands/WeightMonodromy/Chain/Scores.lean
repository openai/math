module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Dominance
public import OAI.NumberTheory.Langlands.Tensor.Penalty.Amplify.Geo

/-!
# Separable bonuses on coupon pairs

At each lane, a degree reallocation extracts a bonus on the smaller
of anchor degree and drive degree (adjusted for multiplicity). Bound
from below by separate (signed) bonuses, via soft truncation; balance
using geometric mean formulas. No independence assumption needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Tensor.Penalty.Amplify

namespace Soft

/-- Soft truncation of k/m at C, less offset a. -/
def payoff (m C a : ℝ) (k : ℕ) :=
  C * (1 - (1 - (m*C)⁻¹)^k) - a

variable {m C d : ℝ}

lemma bounds (hm : 1 ≤ m) (hC : 1 ≤ C) (a k) :
    -a ≤ payoff m C a k ∧ payoff m C a k ≤ C - a ∧ payoff m C a k ≤ k/m - a := by
  have mc := one_le_mul_of_one_le_of_one_le hm hC
  have m0 := zero_lt_one.trans_le hm
  have C0 := zero_lt_one.trans_le hC
  have h := sub_nonneg.mpr (inv_le_one_of_one_le₀ mc)
  simp only [payoff, sub_le_sub_iff_right]
  refine ⟨neg_le_sub_iff_le_add.mpr ?_, mul_le_of_le_one_right C0.le
    (sub_le_self _ (pow_nonneg h _)),?_⟩
  · exact le_add_of_nonneg_left (mul_nonneg C0.le
      (sub_nonneg.mpr (pow_le_one₀ h (sub_le_self _ (by positivity)))))
  · trans C * (k * (m*C)⁻¹)
    · apply mul_le_mul_of_nonneg_left _ C0.le
      rw [sub_eq_add_neg 1 ((m*C)⁻¹)]
      linarith only [one_add_mul_le_pow (a := -(m*C)⁻¹) (by linarith) k]
    · apply le_of_eq; field_simp


lemma slow (hm : 1 ≤ m) (hC : 1 ≤ C) (a) : Slow (payoff m C a) := by
  apply slow_of_bdd (C := C + |a|)
  intro k
  obtain ⟨l,r,-⟩ := bounds hm hC a k
  rw [abs_le]; constructor <;> linarith [le_abs_self a,neg_le_abs a]

lemma value (hm : 1 ≤ m) (hC : 1 ≤ C) (hd : 0 ≤ d) (a) :
    geo d (payoff m C a) = C * d / (m*C+d) - a := by
  have m0 := zero_lt_one.trans_le hm
  have C0 := zero_lt_one.trans_le hC
  have mc := one_le_mul_of_one_le_of_one_le hm hC
  have h := sub_nonneg.mpr (inv_le_one_of_one_le₀ mc)
  have e : 1 - d/(d+1)*(1-(m*C)⁻¹) = (m*C+d)/(m*C*(d+1)) := by field_simp; ring
  have hs := hasSum_geometric_of_lt_one (mul_nonneg (by positivity : 0 ≤ d/(d+1)) h)
    (sub_pos.mp (by rw [e]; positivity))
  apply HasSum.tsum_eq
  convert! ((hasSum_geoWeight hd).mul_left (C-a)).sub ((hs.div_const (d+1)).mul_left C) using 1
  · ext
    rw [payoff,geoWeight,mul_pow]
    ring
  · rw [e]; field_simp; ring

end Soft


namespace Job

variable (J : Job) {d n : ℝ}

def cap (n) := 1 + n / J.ε

lemma cap_one (h : 0 ≤ n) : 1 ≤ J.cap n :=
  le_add_of_nonneg_right (div_nonneg h J.εpos.le)

lemma real_one : (1 : ℝ) ≤ J.m := by exact_mod_cast J.one

lemma anchor_payoff (hd : 0 ≤ d) (hn : 0 ≤ n) (h : n ≤ J.α * d) :
    -(J.ε*n+2) ≤ geo d (Soft.payoff 1 (J.cap n) (J.cap n)) := by
  have a : n ≤ J.ε^3 * d := h.trans (mul_le_mul_of_nonneg_right
    (J.α_small.trans (pow_le_pow_of_le_one J.εpos.le (by linarith [J.tiny]) (by norm_num))) hd)
  have z : (n/J.ε)^2 ≤ J.ε*n*d := by
    rw [div_pow,div_le_iff₀ (pow_pos J.εpos _)]
    linarith only [mul_le_mul_of_nonneg_left a hn]
  have c : 0 < J.cap n := zero_lt_one.trans_le (J.cap_one hn)
  have sq : (J.cap n)^2 ≤ J.ε*n*d + 2*J.cap n := by rw [cap]; linarith only [z]
  rw [Soft.value le_rfl (J.cap_one hn) hd, one_mul,
    le_sub_iff_add_le, le_div_iff₀ (add_pos_of_pos_of_nonneg c hd)]
  linarith only [sq, hd, mul_nonneg (mul_nonneg J.εpos.le hn) c.le]

lemma drive_payoff (hd : 0 ≤ d) (hn : 0 ≤ n) (h : n ≤ J.β * d) :
    (1-J.ε)*n-1 ≤ geo d (Soft.payoff J.m (J.cap n) 1) := by
  have m0 := zero_lt_one.trans_le J.real_one
  have mb : (J.m:ℝ)*n ≤ d := (mul_le_mul_of_nonneg_left h m0.le).trans (by
    rw [← mul_assoc]
    have s := J.share_eq J.m
    rw [J.share_last] at s
    exact mul_le_of_le_one_left hd (by linarith only [J.αpos,s]))
  have e : 0 ≤ 1-J.ε := by linarith [J.tiny]
  have c : 0 < J.cap n := zero_lt_one.trans_le (J.cap_one hn)
  have capn : (1-J.ε)*n ≤ J.ε * J.cap n := by
    rw [cap,mul_add,mul_div_cancel₀ _ J.εpos.ne']
    linarith only [J.εpos,mul_nonneg J.εpos.le hn]
  rw [Soft.value J.real_one (J.cap_one hn) hd, sub_le_sub_iff_right,
    le_div_iff₀ (add_pos_of_pos_of_nonneg (mul_pos m0 c) hd)]
  linarith only [mul_le_mul_of_nonneg_left mb (mul_nonneg e c.le),
    mul_le_mul_of_nonneg_right capn hd]

end Job

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {P}

namespace Rig

variable (g : Rig P)
variable (b : ℝ)

/-- Degree target. -/
def target (l : P.Lane) :=
  b * (g.scale / g.σ) * (((1-J.ε)^3 * P.quota l) / l.1.val)

/-- Per-degree bonus. -/
def reward (l : P.Lane) := g.scale*l.1.val / b

def cutoff (l : P.Lane) := J.cap (g.target b l)

def scoreL : g.Leg J.left → ℕ → ℝ :=
  Sum.elim (fun l k => g.reward b l * Soft.payoff 1 (g.cutoff b l) (g.cutoff b l) k)
    (fun _ _ => 0)

def scoreR : g.Leg J.right → ℕ → ℝ :=
  Sum.elim (fun l k => g.reward b l * Soft.payoff J.m (g.cutoff b l) 1 k)
    (fun _ _ => 0)

variable {b}

lemma reward_pos (hb : 0 < b) (l) : 0 < g.reward b l :=
  div_pos (mul_pos g.scale_pos (P.pos l.1)) hb

lemma target_nonneg (hb : 0 < b) (l) : 0 ≤ g.target b l :=
  mul_nonneg (mul_nonneg hb.le (div_nonneg g.scale_pos.le g.gap.le))
    (div_nonneg (mul_nonneg (pow_nonneg (by linarith [J.tiny]) _) (P.quota_nonneg _))
      (P.pos _).le)

lemma slowL (hb : 0 < b) : ∀ i, Slow (g.scoreL b i)
  | .inl _ => (Soft.slow le_rfl (J.cap_one (g.target_nonneg hb _)) _).mul _
  | .inr _ => slow_const _

lemma slowR (hb : 0 < b) : ∀ i, Slow (g.scoreR b i)
  | .inl _ => (Soft.slow J.real_one (J.cap_one (g.target_nonneg hb _)) _).mul _
  | .inr _ => slow_const _

lemma score_le (hb : 0 < b) (l u v) :
    g.scoreL b (.inl l) u + g.scoreR b (.inl l) v ≤ g.reward b l * ↑(min u (v / J.m)) := by
  simp only [scoreL, scoreR, Sum.elim_inl, ← mul_add, Nat.cast_min]
  apply mul_le_mul_of_nonneg_left _ (g.reward_pos hb l).le
  have c : 1 ≤ g.cutoff b l := J.cap_one (g.target_nonneg hb _)
  obtain ⟨-,a,a'⟩ := Soft.bounds le_rfl c (g.cutoff b l) u
  obtain ⟨-,d,d'⟩ := Soft.bounds J.real_one c 1 v
  rw [div_one] at a'
  have e : (v : ℝ) / J.m < ↑(v / J.m) + 1 :=
    (div_lt_iff₀' (zero_lt_one.trans_le J.real_one)).mpr (by exact_mod_cast Nat.lt_mul_div_succ v J.one)
  exact le_min (by linarith only [a',d]) (by linarith only [d',a,e])

variable (b)

/-- Bonus target before paying tariffs. -/
def harvest :=
  g.scale^2 / g.σ * ((1-2*J.ε)*(1-J.ε)^3 * ∑ l, P.quota l) -
    ∑ l, g.reward b l * 3

/-- Adequate occupancy at all distinguished lanes. -/
structure Ripe (s : Spot) (d : g.Leg s → ℝ) : Prop where
  nonneg : 0 ≤ d
  enough : ∀ l, g.target b l ≤ s.q * d (.inl l)

variable {b}

lemma gain (hb : 0 < b) {dL dR} (hl : g.Ripe b J.left dL) (hr : g.Ripe b J.right dR) :
    g.harvest b ≤ ∑ i, geo (dL i) (g.scoreL b i) + ∑ i, geo (dR i) (g.scoreR b i) := by
  simp only [scoreL, scoreR, Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,
    geo_const (hl.nonneg _), geo_const (hr.nonneg _), Finset.sum_const_zero,add_zero]
  rw [harvest,Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  rw [geo_mul, geo_mul, ← mul_add]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add
    (J.anchor_payoff (hl.nonneg _) (g.target_nonneg hb _) (hl.enough l))
    (J.drive_payoff (hr.nonneg _) (g.target_nonneg hb _) (hr.enough l))) (g.reward_pos hb l).le)
  apply le_of_eq
  rw [show -(J.ε*g.target b l+2) + ((1-J.ε)*g.target b l-1) =
    (1-2*J.ε)*g.target b l - 3 by ring, mul_sub,sub_left_inj,reward,target]
  have := P.pos l.1
  field_simp

end Rig
end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
