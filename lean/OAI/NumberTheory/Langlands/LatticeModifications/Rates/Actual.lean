module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.BaySignals
import OAI.Analysis.Langlands.Growth.Tactic
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Actual ticket, energy, expense
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Lab Bays

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {K : LabelKit} {A : RateAtlas K} {p : Nat.Primes}
variable {m : Micro} {B : ℝ} {Leg : Type} [Fintype Leg] {c : ClockData Leg}
  {h : Chassis c}

open Real EN

/-- Nominal energy per taut leaf. -/
def watt (m : Micro) := m.peak ^ 2 / workerClock m

namespace Stock

variable (w : Stock m) (v : Vocalist A p C)

def energy := Fintype.card w.Leaf * watt m

def leafEcho (x : w.Songs h p) (l : w.Leaf) : Echo v.geo (w.leafLab A h l) :=
  ((v.vox.vibe (x l)).voltage (w.chip l)).scale (workerClock m)⁻¹

abbrev actual (x : w.Songs h p) : Echo v.geo (w.lab A h) :=
  signal _ (w.leafEcho v x)

variable {w v} {x : w.Songs h p} (hx : w.Taut v.vox x)

include hx

lemma leaf_watt (l : w.Leaf) : (w.leafEcho v x l).energy m = watt m := by
  simp only [Echo.energy,leafEcho,RayBeam.scale,(hx l).voltage,watt]
  field_simp

lemma actual_energy : (w.actual v x).energy m = w.energy := by
  refine (signal_energy _ _ m).trans ?_
  simp [leaf_watt hx,energy]

variable [BT.AptAPI.{0}]

lemma rank (hv : v.Valid) : rk (w.coupon v.vox x) = w.target := by
  have g : v.vox.RankLaw := hv.vocal.rankLaw _ _
  rw [coupon,target,← Finset.card_univ, ← Finset.prod_const]
  refine (g.weave.weave _ _).trans ?_
  exact Finset.prod_congr rfl fun l _ => g.rk_leaf _ _ _ (hx l)

lemma actual_bond (hv : v.Valid) :
    Bond v m (w.actual v x) (w.energy/2) (w.coupon v.vox x) := by
  have : w.energy/2 = ∑ _ : w.Leaf, watt m / 2 := by simp [energy,mul_div_assoc]
  rw [this]
  apply Bond.mat hv
  intro l
  erw [Bond,leaf_watt hx,v.vox.leaf_eq _ (hx l)]
  let u := (v.vox.vibe (x l)).voltage (w.chip l)
  change (v.vocal.score u.dir).ge _ ≤ (v.vocal.score (u.scale _).dir).ge _
  have p : 0 < (workerClock m)⁻¹ := by positivity
  rw [hv.vocal.score_scale,abs_of_pos p,Score2.toScore_scale,Score.ge_scale _ p]
  exact le_of_eq (congrArg _ (by unfold watt; field_simp; ring))

end Stock

namespace Stock

variable {w : Stock m} (leaves : Fintype.card w.Leaf ≤ m.lg ^ 10)

include leaves in
lemma energy_le (a : Arcade m B) : w.energy ≤ m.M ^ (0.02 : ℝ) := by
  growth unfold [energy,watt,Micro.peak,Micro.nu] [leaves,a.fast,a.data,Nat.cast_nonneg (α:=ℝ) (Fintype.card w.Leaf)]

private lemma per (hm : BrashM m) :
    quota m (watt m / 2) ≤ exp (m.M ^ (0.01 : ℝ)) * m.leafTail 0 := by
  have g := (abs_le.mp (m.leafTail_bound (s:=0) (by linarith [sq_nonneg m.peak]))).1
  simp only [neg_zero,exp_zero,mul_one,abs_zero,zero_mul] at g
  have : (0^2/2+0+4) / m.peak^2 * m.tail ≤ m.tail/2 := by
    growth unfold [Micro.peak,Micro.nu] [hm,m.tail_pos]
  have k : m.tail/2 ≤ m.leafTail 0 := by linarith
  rw [quota,watt, show -(workerClock m) * (m.peak ^ 2 / workerClock m / 2) = -(m.peak^2)/2 by field_simp]
  rw [Micro.tail] at k
  rw [div_le_iff₀' (by norm_num), div_le_iff₀' (by positivity)] at k
  refine k.trans ?_
  growth unfold [Micro.peak,Micro.nu] [hm,pi_pos,pi_le_four,m.leafTail_pos 0]

include leaves in
lemma target_quota (hm : BrashM m) :
    quota m (w.energy / 2) ≤ exp (m.M ^ (0.1 : ℝ)) * w.target := by
  let n := Fintype.card w.Leaf
  have e : quota m (w.energy / 2) = quota m (watt m / 2) ^ n := by
    rw [energy,quota,quota,← exp_nat_mul]
    unfold n
    ring_nf
  rw [e]
  refine (pow_le_pow_left₀ (quota_pos ..).le (per hm) n).trans ?_
  rw [mul_pow, ← exp_nat_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply exp_le_exp.mpr
  change (n : ℝ) ≤ _ at leaves
  growth [hm, leaves, Nat.cast_nonneg (α:=ℝ) n]

end Stock

namespace Vault

variable (r : Vault A h m B) (v : Vocalist A p C)

/-- Actual quantity. -/
def gross := r.w.energy / 2

/-- Rest-weight target. -/
def net := r.gross - (∑ i, r.energy v i) / 2 - extra B

/-- Global ignition cost unit. -/
def loss (a : Arcade m B) := a.u * a.minor * quota m r.gross

lemma loss_pos (a : Arcade m B) : 0 < r.loss a := by unfold loss; positivity
positivity_by loss _ _ using loss_pos

variable {r v} (leaves : Fintype.card r.w.Leaf ≤ m.lg ^ 10)

include leaves

lemma save (a : Arcade m B) : B^60 * r.loss a ≤ r.stipend a := by
  have e : 100 * B^60 * exp (m.M ^ (0.1 : ℝ)) * a.minor ≤ super m := by
    refine (mul_le_mul_of_nonneg_left a.minor_small
      (by have := a.cash.pos; positivity)).trans ?_
    rw [super,pot,← exp_neg, mul_assoc, ← exp_add, ← le_div_iff₀ (exp_pos _), ← exp_sub]
    have : m.M ≤ -(m.M ^ (0.001 : ℝ)) - (m.M ^ (0.1 : ℝ) + -(m.M ^ (1.1 : ℝ))) := by
      growth [a.data]
    exact le_trans (by growth [a.data]) (exp_le_exp.mpr this)
  unfold loss gross stipend Stock.toll
  have b := a.cash.pos
  calc
    _ ≤ B^60 * (a.u * a.minor * (exp (m.M ^ (0.1 : ℝ)) * r.w.target)) := by
      gcongr
      exact Stock.target_quota leaves a.fast
    _ = r.w.target * (100 * B^60 * exp (m.M ^ (0.1 : ℝ)) * a.minor) * a.u / 100 := by ring
    _ ≤ _ := by gcongr

lemma balance [BT.AptAPI.{0}] (h : r.Valid v) (a : Arcade m B) :
    a.ash * (r.weight v * quota m (r.net v)) ≤ r.stipend a := by
  have e : r.value v + r.net v = r.gross - (Fintype.card r.g.Color + (2 : ℝ)) * extra B := by
    unfold value net tag
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ,
      Fintype.card_option,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
    ring
  rw [← quota_value,← quota_add,Arcade.ash, Arcade.dust]
  have w := a.widen (L:=r.gross) (L':=r.value v + r.net v) (by
    rw [e]
    apply sub_le_sub_left
    growth unfold [extra] [a.riches,h.count,Nat.cast_nonneg (α:=ℝ) (Fintype.card r.g.Color)])
  apply le_trans _ (save leaves a)
  rw [loss, mul_assoc a.u a.minor, ← mul_assoc (B^60)]
  have b := a.cash.pos
  exact le_trans (by ring_nf; exact le_rfl)
    (mul_le_mul_of_nonneg_left w (by positivity))

end Vault
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
