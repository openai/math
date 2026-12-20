module

public import OAI.NumberTheory.RankCircuits.XL.Quasi.Glint
public import OAI.NumberTheory.RankCircuits.XL.Quasi.Moderate
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# Generating functions for glints

Simple q-Pochhammer Lambert expansion with its double series.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Quasi

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.MixedTate.Elliptic
open UpperHalfPlane Filter Topology
local notation "ω" => tatePeriod
open scoped MatrixGroups

open Poch

def streak (q u : ℂ) (i : ℕ) := iteratedDeriv i (fun z => H q (u * Complex.exp z)) 0

private def bead (q u : ℂ) (i : ℕ) (p : ℕ × ℕ) : ℂ :=
  (p.2 + 1 : ℂ)^i * (u*q^p.1)^(p.2+1)

private def cap (q : ℂ) (R : ℝ) (i : ℕ) (p : ℕ × ℕ) : ℝ :=
  ‖q‖^p.1 * ((p.2 + 1 : ℝ)^i * R^(p.2+1))

variable {q u : ℂ}

private lemma cap_sum (hq : ‖q‖ < 1) {R : ℝ} (h : 0 ≤ R) (r : R < 1) (i : ℕ) :
    Summable (cap q R i) := by
  have d0 : Summable (fun n : ℕ => (n:ℝ)^i * R^n) := by
    apply summable_pow_mul_geometric_of_norm_lt_one
    simpa [abs_of_nonneg h]
  have d := (summable_nat_add_iff 1).mpr d0
  push_cast at d
  have s := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_of_nonneg d
    (fun n => by dsimp; positivity) (fun n => by dsimp; positivity)
  exact s

private lemma bead_le (hq : ‖q‖ < 1) {R : ℝ} (r : ‖u‖ ≤ R) (i : ℕ) (p) :
    ‖bead q u i p‖ ≤ cap q R i p := by
  rw [bead, cap, norm_mul, norm_pow, norm_pow, norm_mul, norm_pow, mul_pow,
    mul_comm (‖u‖^_), mul_left_comm]
  have h := (norm_nonneg u).trans r
  gcongr
  · exact pow_le_of_le_one (by positivity) (pow_le_one₀ (norm_nonneg _) hq.le) (by omega)
  · exact (norm_add_le ..).trans (by simp)

private lemma bead_zero (hq : ‖q‖ < 1) (hu : ‖u‖ < 1) :
    HasSum (bead q u 0) (H q u) := by
  let f (n : ℕ) := H q (u*q^n)
  have fiber (n : ℕ) : HasSum (fun j => bead q u 0 (n,j)) (f n - f (n+1)) := by
    have h : ‖u*q^n‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)).trans_lt hu
    rw [show f n - f (n+1) = (u*q^n)*(1-u*q^n)⁻¹ by
      unfold f
      rw [pow_succ, ← mul_assoc, H_rec hq (unit_ne hq h), add_sub_cancel_right, div_eq_mul_inv]]
    exact ((hasSum_geometric_of_norm_lt_one h).mul_left _).congr_fun (by simp [bead, pow_succ'])
  have hs := (cap_sum hq (norm_nonneg _) hu 0).of_norm_bounded (bead_le hq le_rfl 0)
  have lim : Tendsto f atTop (𝓝 0) := by
    have : Tendsto (fun n : ℕ => u*q^n) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul u
    rw [← show H q 0 = 0 by simp [H]]
    exact (H_joint (a:=0) hq (by simp)).slice.continuousAt.tendsto.comp this
  refine hs.hasSum_iff.mpr (tendsto_nhds_unique
    (hs.hasSum.prod_fiberwise (g := fun n => f n - f (n+1)) fiber).tendsto_sum_nat ?_)
  simpa only [Finset.sum_range_sub', sub_zero, show f 0 = H q u by simp [f]] using lim.const_sub (f 0)

private lemma bead_series (hq : ‖q‖ < 1) (i : ℕ) {z : ℂ} (hz : ‖u*Complex.exp z‖ < 1) :
    HasSum (bead q (u*Complex.exp z) i) (iteratedDeriv i (fun w => H q (u*Complex.exp w)) z) := by
  induction i generalizing z with
  | zero => simpa using bead_zero hq hz
  | succ i ih =>
    obtain ⟨R,hR,r⟩ := exists_between hz
    let U := {w | ‖u*Complex.exp w‖ < R}
    have op : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    let f p w := bead q (u*Complex.exp w) i p
    have e : iteratedDeriv i (fun w => H q (u*Complex.exp w)) =ᶠ[𝓝 z] fun w => ∑' p, f p w := by
      filter_upwards [op.mem_nhds hR] with w hw
      exact (ih (lt_trans hw r)).tsum_eq.symm
    rw [iteratedDeriv_succ, e.deriv_eq]
    refine (Complex.hasSum_deriv_of_summable_norm (F := f)
      (cap_sum hq ((norm_nonneg _).trans hR.le) r i)
      (by intro p; unfold f bead; fun_prop) op
      (fun p w hw => bead_le hq (le_of_lt hw) i p) hR).congr_fun ?_
    intro p
    unfold f bead
    rw [((((Complex.hasDerivAt_exp z).const_mul u).mul_const _).fun_pow _ |>.const_mul _).deriv]
    rw [Nat.add_sub_cancel]; push_cast; rw [pow_succ, pow_succ]; ring

variable {N : ℕ} [NeZero N] {s : ZMod N}

local notation "ζ" => ZMod.stdAddChar

def ray (s b : ZMod N) (q : ℂ) := ζ b * q^s.val

private lemma ray_lt (hs : s ≠ 0) (b) (hq : ‖q‖ < 1) : ‖ray s b q‖ < 1 := by
  rw [ray, norm_mul, AddChar.norm_apply, one_mul, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hq (by simpa)

private lemma ray_knot (s b : ZMod N) (τ : ℍ) :
    ex (knot s b (times N τ)) = ray s b (ex τ) := by
  have ne : (N:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
  have h : ex (b.val/(N:ℂ)) = ζ b := by
    simpa [ex, tatePeriod, ← mul_div_assoc] using
      (ZMod.stdAddChar_coe (N:=N) b.val).symm
  rw [knot, coe_times (NeZero.pos N), add_div,
    show s.val * ((N:ℂ)*τ) / N = s.val * (τ:ℂ) by field_simp,
    ex_add, h, ex_nat, mul_comm]
  rfl

private lemma ray_pair (hs : s ≠ 0) (b) (q : ℂ) :
    ray s b q * ray (-s) (-b) q = q^N := by
  have : NeZero s := ⟨hs⟩
  rw [ray, ray, mul_mul_mul_comm, ← AddChar.map_add_eq_mul, add_neg_cancel,
    AddChar.map_zero_eq_one, one_mul, ← pow_add, ZMod.val_neg_of_ne_zero,
    Nat.add_sub_of_le (ZMod.val_lt s).le]

def floorGlow (s : ZMod N) (i : ℕ) :=
  if i=0 then 1/2 - s.val/(N:ℂ) else 0

lemma gleam_Lambert (hs : s ≠ 0) (b) (i) (τ : ℍ) :
    gleam s b i τ = floorGlow s i +
      (streak ((ex τ)^N) (ray s b (ex τ)) i -
        (-1)^i * streak ((ex τ)^N) (ray (-s) (-b) (ex τ)) i) := by
  let q := ex τ
  let t := times N τ
  have et : ex t = q^N := by rw [coe_times (NeZero.pos N), ex_nat]
  let f (s b : ZMod N) z := H (q^N) (ray s b q * Complex.exp z)
  let g z := f (-s) (-b) (-1*z)
  let C (_ : ℂ) := 1/2 - s.val/(N:ℂ)
  have ev : glint s b τ =ᶠ[𝓝 0] C + (f s b - g) := by
    filter_upwards [nearby_knot hs b t 1] with z hz
    rw [one_mul] at hz
    have u : ex (knot s b t + z/ω) = ray s b q * Complex.exp z := by
      rw [ex_add, ray_knot, show ex (z/ω) = Complex.exp _ from rfl, mul_div_cancel₀ _ tatePeriod_ne_zero]
    have v : ex (t - (knot s b t + z/ω)) = ray (-s) (-b) q * Complex.exp (-1*z) := by
      rw [ex_sub, div_eq_iff (ex_ne _), et, u, mul_mul_mul_comm,
        mul_comm (ray _ _ _), ray_pair hs, ← Complex.exp_add]
      ring_nf; simp
    rw [glint, flick, L_formula hz, mul_div_cancel_left₀ _ tatePeriod_ne_zero, et, u, v,
      Pi.add_apply, Pi.sub_apply]
    unfold C g f
    ring
  have hq : ‖q^N‖ < 1 := by rw [← et]; exact ex_lt t
  have an {s : ZMod N} (hs : s ≠ 0) (b) : AnalyticAt ℂ (f s b) 0 :=
    (H_joint hq (unit_ne hq (by simpa using ray_lt hs b (ex_lt τ)))).slice.comp
      (f := fun z => ray s b q * Complex.exp z) (by fun_prop)
  have ag : AnalyticAt ℂ g 0 :=
    AnalyticAt.comp (f := fun z => -1*z) (g := f (-s) (-b))
      (by simpa using an (neg_ne_zero.mpr hs) (-b)) (by fun_prop)
  rw [gleam, ev.iteratedDeriv_eq,
    iteratedDeriv_add (f := C) (analyticAt_const.contDiffAt)
      (((an hs b).sub ag).contDiffAt),
    iteratedDeriv_sub (an hs b).contDiffAt ag.contDiffAt]
  unfold C g
  rw [iteratedDeriv_const, jet_rescale (an (neg_ne_zero.mpr hs) (-b))]
  rfl

def spark (s b : ZMod N) (i : ℕ) (p : ℤ × ℤ) : ℂ :=
  if 0 < p.1 * p.2 ∧ (p.2 : ZMod N) = s then
    Int.sign p.1 * (p.1 : ℂ)^i * ζ ((p.1 : ZMod N)*b)
  else 0

def degreeSpark (p : ℤ × ℤ) := (p.1 * p.2).toNat

private lemma positive_sum (hs : s ≠ 0) (b) (i : ℕ) (hq : ‖q‖ < 1) :
    HasSum (fun p => if 0 < p.1 then spark s b i p * q^degreeSpark p else 0)
      (streak (q^N) (ray s b q) i) := by
  let index (p : ℕ × ℕ) : ℤ × ℤ := (p.2+1, s.val + N*p.1)
  have inj : Function.Injective index := by
    rintro ⟨k,a⟩ ⟨l,d⟩ h
    simp [index, NeZero.ne N] at h
    simp [h]
  refine (inj.hasSum_iff ?_).mp ?_
  · rintro ⟨a,j⟩ h
    dsimp
    split
    · rename_i hp
      rw [spark, ite_eq_right, zero_mul]
      rintro ⟨p,e⟩
      have jp : 0 < j := pos_of_mul_pos_right p hp.le
      have e : (j.toNat : ZMod N) = s := by simpa [jp.le] using e
      apply h
      refine ⟨(j.toNat / N, (a-1).toNat), Prod.ext (by simp [index]; omega) ?_⟩
      simp only [index, ← e, ZMod.val_natCast]
      have h := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div j.toNat N)
      push_cast at h
      exact h.trans (Int.toNat_of_nonneg jp.le)
    · rfl
  · have hv := bead_series (q := q^N)
      (by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (NeZero.ne N))
      (u := ray s b q) i (z := 0) (by simpa using ray_lt hs b hq)
    rw [Complex.exp_zero, mul_one] at hv
    refine hv.congr_fun ?_
    rintro ⟨k,a⟩
    have hp : (0 : ℤ) < a+1 := by omega
    have hs' : s.val ≠ 0 := by simpa
    have j : (0 : ℤ) < s.val + N*k := by positivity
    simp only [Function.comp_apply, spark, index, bead, ray, degreeSpark]
    rw [ite_eq_left hp, ite_eq_left ⟨mul_pos hp j, by simp⟩, Int.sign_eq_one_of_pos hp,
      show (((a:ℤ)+1)*(s.val + N*k)).toNat = (s.val+N*k)*(a+1) by
        rw [mul_comm]
        exact_mod_cast (Int.toNat_natCast ((s.val+N*k)*(a+1))) ]
    push_cast
    rw [show ((a:ZMod N)+1) * b = (a+1) • b by simp [nsmul_eq_mul], AddChar.map_nsmul_eq_pow,
      pow_mul, pow_add q, pow_mul q, mul_assoc (ζ b), mul_pow (ζ b)]
    ring

private lemma negSpark (s b : ZMod N) (i : ℕ) (p : ℤ × ℤ) :
    (-1)^i * spark (-s) (-b) i (-p) = -spark s b i p := by
  simp only [spark, Prod.fst_neg, Prod.snd_neg, neg_mul_neg, Int.cast_neg, neg_inj]
  split
  · rw [Int.sign_neg, Int.cast_neg]
    rw [← mul_assoc, mul_left_comm, ← mul_pow]
    ring
  · ring

lemma spark_sum (hs : s ≠ 0) (b) (i : ℕ) (τ : ℍ) :
    HasSum (fun p => spark s b i p * (ex τ)^degreeSpark p)
      (gleam s b i τ - floorGlow s i) := by
  rw [gleam_Lambert hs, add_sub_cancel_left]
  have hn := (Equiv.neg (ℤ × ℤ)).hasSum_iff.mpr
    (positive_sum (neg_ne_zero.mpr hs) (-b) i (ex_lt τ))
  refine ((positive_sum hs b i (ex_lt τ)).sub (hn.mul_left ((-1)^i))).congr_fun ?_
  intro p
  simp only [Function.comp_apply, show Equiv.neg _ p = -p from rfl, Prod.fst_neg]
  rcases lt_trichotomy 0 p.1 with h|h|h
  · rw [ite_eq_left h, ite_eq_right (by omega), mul_zero, sub_zero]
  · simp [spark, ← h]
  · rw [ite_eq_right (by omega), ite_eq_left (by omega), ← mul_assoc, negSpark,
      show degreeSpark (-p) = degreeSpark p by simp [degreeSpark]]
    ring

end OAI.NumberTheory.RankCircuits.XL.Quasi
