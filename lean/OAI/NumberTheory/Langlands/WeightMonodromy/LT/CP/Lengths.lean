module

public import OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP.Checkpoint
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Suitable depths and rate for the height test

W ≥ T is the target log-house; test a batch [W, 2*W], exploiting
prior bounds up to `half T W`.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
open scoped _root_.OAI.Analysis.Langlands
open Analysis.Langlands ArithmeticGeometry.Langlands

open _root_.Filter Real Corner
open Incidence.Packets

variable {I : Type} {U : UFrame I} {T : I → ℝ}

@[expose] public section

def mesh (T : ℝ) := T⁻¹
def toll (T : ℝ) := (√(√T))⁻¹
def returnMin (T : ℝ) := (log T ^ 5)⁻¹

end

section

variable (ht : Huge (U.cls T))
include ht

public theorem good_mesh : ∀ᶠ i in U.f,
    0 < mesh (T i) ∧ mesh (T i) ≤ 1 ∧ rapid (T i) ≤ (mesh (T i)^2)^4 := by
  simp only [eventually_and]
  refine ⟨?_, ?_, ?_⟩ <;> growth unfold [mesh, rapid] [ht]

private theorem cost {A Z : ℝ} (hA : 0 < A) (hZ : 0 < Z) :
    ∀ᶠ i in U.f, fee (mesh (T i)) A (Z*toll (T i)) ≤ (log (T i)^30)⁻¹ := by
  have undo : ∀ᶠ i in U.f, |lossFee (1000*A) (Z*toll (T i))| ≤ (log (T i)^40)⁻¹ := by
    growth unfold [lossFee, undoFee, shortfall, toll] [ht, hA, hZ]
  growth unfold [fee, mesh] [ht, hA, Panel.evalConst_pos, undo]

public theorem reject {A B : ℝ} {m : I → ℝ} {K : Type} [NontriviallyNormedField K]
    (hm : ∀ᶠ i in U.f, margin (T i) ≤ m i) (R : Rows (AbsGal ℚ) K)
    (hA : 0 < A) (hB : 0 < B) :
    ∀ᶠ i in U.f, toll (T i) ≤ returnMin (T i) ∧
      fee (mesh (T i)) A (Shop.leak R (toll (T i))) <
        2*(returnMin (T i)-toll (T i))*(m i/B - rapid (T i)) := by
  have diff : ∀ᶠ i in U.f, (log (T i)^6)⁻¹ ≤ returnMin (T i)-toll (T i) := by
    growth unfold [returnMin, toll] [ht]
  rw [eventually_and]
  constructor
  · growth [ht, diff]
  have bound := cost ht hA (show (0:ℝ) < 40*(Fintype.card R.ι+1:ℝ)^2 by positivity)
  have low : ∀ᶠ i in U.f, (log (T i)^21)⁻¹ ≤ m i/B - rapid (T i) := by
    growth unfold [margin, rapid] [ht, hm, hB]
  have cheap : ∀ᶠ i in U.f,
      (log (T i)^30)⁻¹ < 2*(log (T i)^6)⁻¹ * (log (T i)^21)⁻¹ := by growth [ht]
  have lpos : ∀ᶠ i in U.f, 0 ≤ log (T i) := by growth [ht]
  filter_upwards [bound, diff, low, cheap, lpos] with i bound diff low cheap lp
  exact (lt_of_le_of_lt bound cheap).trans_le
    (mul_le_mul (mul_le_mul_of_nonneg_left diff (by norm_num)) low (by positivity)
      (mul_nonneg (by norm_num) (le_trans (by positivity) diff)))

end

open Incidence.Packets.Height
variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable (c : Codec E K)


@[expose] public section

def steps (x : ℝ) := ⌈x / log c.base⌉₊
def depth (W : ℝ) := 5 * steps c (2*W)

variable (K) in
def rate (n : ℕ) := (n * bps K)⁻¹

end

private theorem suitable {T W : ℝ}
    (half0 : 0 ≤ half T W) (halfW : half T W ≤ 2*W)
    (big : 1 + 4*c.C < exp (2*W))
    (roomy : 2*log c.base + tail c ≤ room T W)
    (pay : returnMin T ≤ rate K (depth c W) * room T W) :
    ∃ a b d, Range c (depth c W) a b d √T (half T W) W
      (rate K (depth c W)) (returnMin T) := by
  let a := steps c (2*W)
  let j := steps c (half T W)
  have hp := log_pos c.one_lt_base
  have ja : j ≤ a := Nat.ceil_mono (div_le_div_of_nonneg_right halfW hp.le)
  have shift : half T W ≤ j * log c.base := (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have wide : exp (2*W) ≤ c.base ^ a := by
    rw [← le_log_iff_exp_le (pow_pos c.base_pos _), log_pow]
    exact (div_le_iff₀ hp).mp (Nat.le_ceil _)
  refine ⟨a, a+j, a+j+j, by omega, by omega, by change _ ≤ 5*a; omega,
    ?_, ?_, wide.trans (pow_le_pow_right₀ c.one_lt_base.le (by omega)), ?_, ?_⟩
  · push_cast
    linarith [sqrt_nonneg T]
  · push_cast
    linarith [sqrt_nonneg T]
  · calc
      _ ≤ c.base^a * c.base^a + 4*c.C*c.base^(3*a) := add_le_add
        (mul_le_mul_of_nonneg_left wide (pow_pos c.base_pos _).le)
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ c.one_lt_base.le (by omega)) (by linarith [c.C_pos]))
      _ ≤ (1+4*c.C) * c.base^(3*a) := by
        rw [← pow_add, add_mul, one_mul]
        exact add_le_add (pow_le_pow_right₀ c.one_lt_base.le (by omega)) le_rfl
      _ < c.base^a * c.base^(3*a) :=
        mul_lt_mul_of_pos_right (big.trans_le wide) (pow_pos c.base_pos _)
      _ ≤ _ := by rw [← pow_add]; exact pow_le_pow_right₀ c.one_lt_base.le (by change _ ≤ 5*a; omega)
  · have nn : 0 ≤ rate K (depth c W) := by unfold rate; have := bps_pos (K := K); positivity
    refine pay.trans (mul_le_mul_of_nonneg_left ?_ nn)
    have excess : (j:ℝ)-1 ≤ half T W / log c.base :=
      sub_le_iff_le_add.mpr (Nat.ceil_lt_add_one (by positivity)).le
    have hj := (le_div_iff₀ hp).mp excess
    unfold half at hj
    push_cast
    linear_combination 2*hj + roomy

variable {W : I → ℝ} (ht : Huge (U.cls T)) (hw : ∀ᶠ i in U.f, T i ≤ W i)
include ht hw

public theorem depth_cmp :
    U.cls (fun i => (depth c (W i) : ℝ)) ≼ₙ U.cls W ∧
    U.cls T ≼ₙ U.cls (fun i => (depth c (W i) : ℝ)) := by
  constructor <;> growth unfold [depth, steps] [ht, hw, log_pos c.one_lt_base]

public theorem enough_range :
    ∀ᶠ i in U.f, ∃ a b d, Range c (depth c (W i)) a b d √(T i)
      (half (T i) (W i)) (W i) (rate K (depth c (W i))) (returnMin (T i)) := by
  have pay : ∀ᶠ i in U.f,
      returnMin (T i) ≤ rate K (depth c (W i)) * room (T i) (W i) := by
    growth unfold [rate, room, returnMin] [ht, hw, depth_cmp c ht hw, bps_pos (K := K)]
  refine pay.mp <| Eventually.mp ?_ <| Eventually.mp ?_ <| Eventually.mp ?_ <|
    Eventually.mp ?_ <| Eventually.of_forall fun i => suitable c
  all_goals growth unfold [half, room] [ht, hw]

omit hw

variable (R : Rows (AbsGal ℚ) K)
variable {n : I → ℕ} (hn : U.cls T ≼ₙ U.cls (fun i => (n i : ℝ)))

include hn

public theorem n_large : Huge (U.cls (fun i => (n i : ℝ))) := by
  growth [ht, hn]

variable (K) in
public theorem rate_pos : ∀ᶠ i in U.f, 0 < rate K (n i) := by
  growth unfold [rate] [n_large ht hn, bps_pos (K := K)]

private theorem alleys {J : ℝ} (hJ : 0 ≤ J) :
    ∀ᶠ i in U.f, ∀ a ≤ n i, rate K (n i) * laneFee c R J a (n i) ≤ toll (T i) := by
  rw [U.eventually_forall]
  intro a
  by_contra h
  replace h : ∀ᶠ i in U.f, ¬(a i ≤ n i →
      rate K (n i) * laneFee c R J (a i) (n i) ≤ toll (T i)) := Ultrafilter.eventually_not.mpr h
  push Not at h
  rw [eventually_and] at h
  have card : (0 : ℝ) < Fintype.card R.ι := by positivity
  have small : ∀ᶠ i in U.f, |bitsFee c R (n i)| ≤ √(√(n i : ℝ)) := by
    growth unfold [bitsFee, width] [n_large ht hn, card, bps_pos (K := K)]
  growth unfold [rate, toll, laneFee] [ht, hn, bps_pos (K := K), small, hJ, h.1, h.2]

@[expose] public def amplitude := √(Fintype.card R.ι)

omit ht hn [LocalFld K] [IsUltrametricDist K] in
public theorem amplitude_pos : 0 < amplitude R := by
  unfold amplitude; positivity

open Panel

public theorem enough_shelf {k F J} (frame : FramesRule c R k F)
    (hJ : 0 ≤ J) (cross : Tile.Cross.{0} J) :
    ∀ᶠ i in U.f, ∀ b ≤ n i,
    ∀ {C D : Ac.{0}} [Abel C] [Measured C] [Abel D] [Measured D] [LengthComplete D],
    ∀ (X : C), len C X = 1 →
    ∀ P : Panel (Tape R (n i)) C D, P.rate = rate K (n i) → P.Sparse →
      Shop.Shelf c R P X k b (amplitude R) (mesh (T i)) √(T i) (toll (T i)) := by
  have easy : ∀ᶠ i in U.f,
      mesh (T i)^4 ≤ toll (T i) ∧
      2001 * evalConst * mesh (T i) * amplitude R * amplitude R ≤ toll (T i) ∧
      F * (√(rate K (n i)) + mesh (T i) * amplitude R) ≤ toll (T i) ∧
      rate K (n i) * goodFee c √(T i) ≤ toll (T i) ∧
      rate K (n i) * log c.carry ≤ toll (T i) := by
    simp only [eventually_and]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      growth unfold [rate, mesh, toll, goodFee] [ht, hn, bps_pos (K := K)]
  filter_upwards [easy, alleys c ht R hn hJ, good_mesh ht, rate_pos K ht hn]
    with i ei lanes mesh pos b bn C D _ _ _ _ _ X len P eq sparse
  obtain ⟨small, fee, ff, cheap, carry⟩ := ei
  have unit : P.rate * (n i * bps K) = 1 := eq.symm ▸ inv_mul_cancel₀ (inv_pos.mp pos).ne'
  refine ⟨sparse, len,
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr bn)
      bps_pos.le) P.rate_nonneg).trans unit.le,
    ?_, bn, sqrt_nonneg _, mesh.1, small, fee, ⟨F, frame, eq.symm ▸ ff⟩,
    ⟨J, hJ, cross, fun a ha => eq.symm ▸ lanes a (ha.trans bn)⟩,
    eq.symm ▸ cheap, eq.symm ▸ carry⟩
  rw [Cap, amplitude, width, mul_left_comm, unit, mul_one]

end OAI.NumberTheory.Langlands.WeightMonodromy.LT.CP
