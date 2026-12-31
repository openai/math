module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Digits
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.NumberTheory.NumberField.House

/-!
# Widths of literals

House bounds are uniform in degree. Such bounds also control
cardinalities of ranges of integers, by reduction modulo a rational
integer a little larger than twice the radius.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse

open NumberField ArithmeticIntersections Real

variable {K : GField}

/-- Absolute house bound. -/
def SmallAt (y : 𝓞 K) (r : ℝ) : Prop := ∀ σ : K →+* ℂ, ‖σ (algebraMap _ K y)‖ ≤ r

namespace SmallAt

variable {x y : 𝓞 K} {r s : ℝ}

lemma mono (h : SmallAt x r) (hrs : r ≤ s) : SmallAt x s := fun σ => (h σ).trans hrs

lemma nonneg (h : SmallAt x r) : 0 ≤ r :=
  (norm_nonneg _).trans (h (Classical.ofNonempty))

lemma zero (hr : 0 ≤ r) : SmallAt (K := K) 0 r := by
  intro σ; simpa

lemma add (hx : SmallAt x r) (hy : SmallAt y s) : SmallAt (x+y) (r+s) := by
  intro σ
  rw [map_add, map_add]
  exact (norm_add_le _ _).trans (add_le_add (hx σ) (hy σ))

lemma mul (hx : SmallAt x r) (hy : SmallAt y s) : SmallAt (x*y) (r*s) := by
  intro σ
  rw [map_mul, map_mul, norm_mul]
  exact mul_le_mul (hx σ) (hy σ) (norm_nonneg _) hx.nonneg

lemma neg (hx : SmallAt x r) : SmallAt (-x) r := by
  intro σ
  rw [map_neg, map_neg, norm_neg]
  exact hx σ

lemma sub (hx : SmallAt x r) (hy : SmallAt y s) : SmallAt (x-y) (r+s) := by
  rw [sub_eq_add_neg]
  exact hx.add hy.neg

lemma pow (hx : SmallAt x r) (n : ℕ) : SmallAt (x^n) (r^n) := by
  intro σ
  rw [map_pow, map_pow, norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (hx σ) _

lemma intCast (a : ℤ) : SmallAt (a : 𝓞 K) |(a : ℝ)| := by
  intro σ
  rw [map_intCast, map_intCast, Complex.norm_intCast]

lemma natCast (a : ℕ) : SmallAt (a : 𝓞 K) a := by
  intro σ
  rw [map_natCast, map_natCast, Complex.norm_natCast]

lemma sum {ι : Type*} {S : Finset ι} {f : ι → 𝓞 K} {g : ι → ℝ}
    (h : ∀ i ∈ S, SmallAt (f i) (g i)) :
    SmallAt (∑ i ∈ S, f i) (∑ i ∈ S, g i) := by
  intro σ
  rw [map_sum, map_sum]
  exact norm_sum_le_of_le _ fun i hi => h i hi _

lemma sum_le {ι : Type*} {S : Finset ι} {f : ι → 𝓞 K}
    (h : ∀ i ∈ S, SmallAt (f i) r) :
    SmallAt (∑ i ∈ S, f i) (S.card*r) := by
  simpa only [Finset.sum_const, nsmul_eq_mul] using SmallAt.sum h

lemma eq_zero_of_red_zero {m : ℕ+}
    (hx : SmallAt x r) (hm : r < (m : ℕ)) (h0 : OKMod.mk K m x = 0) : x = 0 := by
  obtain ⟨z,rfl⟩ := OKMod.mk_eq_zero.mp h0
  by_cases hz : z = 0
  · rw [hz,mul_zero]
  obtain ⟨σ,hσ⟩ := exists_conjugate_one_le_norm hz
  specialize hx σ
  rw [map_mul, map_mul, norm_mul, map_natCast, map_natCast, Complex.norm_natCast] at hx
  exact False.elim <| hm.not_ge <|
    (le_mul_of_one_le_right (Nat.cast_nonneg _) hσ).trans hx

lemma red_sep {m : ℕ+}
    (hx : SmallAt x r) (hy : SmallAt y s) (hm : r+s < (m : ℕ))
    (h : OKMod.mk K m x = OKMod.mk K m y) : x = y :=
  sub_eq_zero.mp <| (hx.sub hy).eq_zero_of_red_zero hm <| by rw [map_sub,h,sub_self]

end SmallAt

/-- House ball in the ring of integers. -/
def Ball (K : GField) (r : ℝ) := {y : 𝓞 K | SmallAt y r}

lemma ball_inj {m : ℕ+} {r : ℝ} (hr : 2*r < (m : ℕ)) :
    Function.Injective (fun x : Ball K r => OKMod.mk K m x.val) := by
  rw [two_mul] at hr
  rintro ⟨x,hx⟩ ⟨y,hy⟩ h
  exact Subtype.ext (SmallAt.red_sep hx hy hr h)

set_option backward.isDefEq.respectTransparency.types false in
instance (r : ℝ) : Finite (Ball K r) :=
  Finite.of_injective _ (ball_inj (m := ⟨⌈2*r⌉₊+1, Nat.succ_pos _⟩)
    ((Nat.le_ceil _).trans_lt (by exact_mod_cast Nat.lt_succ_self _)))

lemma nonempty_ball {r : ℝ} (hr : 0 ≤ r) : Nonempty (Ball K r) :=
  ⟨⟨0,SmallAt.zero hr⟩⟩

lemma card_ball_le {r : ℝ} (hr : 0 ≤ r) :
    (Nat.card (Ball K r) : ℝ) ≤ (2*r+1)^K.d := by
  let m : ℕ+ := ⟨⌊2*r⌋₊+1,Nat.succ_pos _⟩
  have hm : 2*r < ((m : ℕ) : ℝ) := by simpa [m] using Nat.lt_floor_add_one (2*r)
  have hm' : ((m : ℕ) : ℝ) ≤ 2*r+1 := by
    simpa [m] using Nat.floor_le (mul_nonneg (show (0 : ℝ) ≤ 2 by norm_num) hr)
  have hc := Nat.card_le_card_of_injective _ (ball_inj (K := K) hm)
  rw [OKMod.card] at hc
  refine le_trans ?_ (pow_le_pow_left₀ (Nat.cast_nonneg _) hm' _)
  exact_mod_cast hc

lemma log_card_ball_le {r s : ℝ} (hr : 0 ≤ r) (he : 2*r+1 ≤ exp s) :
    log (Nat.card (Ball K r)) ≤ K.d * s := by
  have := nonempty_ball (K := K) hr
  rw [← log_exp (K.d * s), exp_nat_mul]
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    ((card_ball_le hr).trans (pow_le_pow_left₀ (by positivity) he _))

private lemma cheap_step {n : ℕ} {f : ℕ → ℝ} {c : ℝ}
    (hn : 0 < n) (h : f n ≤ f 0 + n*c) : ∃ i < n, f (i+1) ≤ f i + c := by
  by_contra! w
  apply h.not_gt
  rw [← lt_sub_iff_add_lt', ← Finset.sum_range_sub f,
      show (n : ℝ)*c = ∑ _i ∈ Finset.range n, c from by simp]
  exact Finset.sum_lt_sum_of_nonempty ⟨0,Finset.mem_range.mpr hn⟩
    (fun i hi => lt_sub_iff_add_lt'.mpr (w i (Finset.mem_range.mp hi)))

/-- An additive radius increment of very low entropy. -/
lemma ball_cheap {r G ε : ℝ} {n : ℕ}
    (hr : 0 ≤ r) (hn : 0 < n)
    (he : 2*(n*r) + 1 ≤ exp G) (hn' : G ≤ n*ε) :
    ∃ s, 0 ≤ s ∧ s+r ≤ n*r ∧
      log (Nat.card (Ball K (s+r))) ≤ log (Nat.card (Ball K s)) + K.d*ε := by
  let f (i : ℕ) := log (Nat.card (Ball K (i*r)))
  have hf : 0 ≤ f 0 := log_nonneg (by
    have := nonempty_ball (K := K) (r := (↑(0:ℕ))*r) (by simp)
    exact Nat.one_le_cast.mpr Nat.card_pos)
  have ht : f n ≤ f 0 + n*(K.d*ε) :=
    le_trans (log_card_ball_le (by positivity) he) <| by
      rw [mul_left_comm (n : ℝ)]
      exact (mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg _)).trans (le_add_of_nonneg_left hf)
  obtain ⟨i,hi,h⟩ := cheap_step hn ht
  unfold f at h
  rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
  refine ⟨i*r, by positivity, ?_, h⟩
  rw [← add_one_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) hr

variable {X : Type*}

/-- Log-size bound on a literal. -/
def Fits (f : X → 𝓞 K) (w : ℝ) : Prop := ∀ x, SmallAt (f x) (exp w)

namespace Fits

variable {f g : X → 𝓞 K} {w u : ℝ}

lemma mono (h : Fits f w) (hw : w ≤ u) : Fits f u :=
  fun x => (h x).mono (exp_le_exp.mpr hw)

lemma zero : Fits (0 : X → 𝓞 K) w := fun _ => SmallAt.zero (exp_pos _).le

lemma neg (hf : Fits f w) : Fits (-f) w := fun x => (hf x).neg

lemma mul (hf : Fits f w) (hg : Fits g u) : Fits (f*g) (w+u) :=
  fun x => ((hf x).mul (hg x)).mono (exp_add ..).symm.le

lemma add (hf : Fits f w) (hg : Fits g w) : Fits (f+g) (w+1) :=
  fun x => ((hf x).add (hg x)).mono <| by
    rw [exp_add,← mul_two]
    exact mul_le_mul_of_nonneg_left
      (by simpa only [one_add_one_eq_two] using add_one_le_exp (1 : ℝ)) (exp_pos _).le

lemma sub (hf : Fits f w) (hg : Fits g w) : Fits (f-g) (w+1) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

lemma pow (hf : Fits f w) (n : ℕ) : Fits (f^n) (n*w) :=
  fun x => ((hf x).pow _).mono (exp_nat_mul ..).symm.le

lemma natCast {a : ℕ} (ha : a ≤ exp w) : Fits (fun _ : X => (a : 𝓞 K)) w :=
  fun _ => (SmallAt.natCast a).mono ha

lemma shift (hf : Fits f w) (p : Nat.Primes) (i : ℕ) :
    Fits (fun x => (p : 𝓞 K)^i * f x) (i * log (p : ℕ) + w) :=
  ((Fits.natCast (exp_log (Nat.cast_pos.mpr p.prop.pos)).symm.le).pow i).mul hf

lemma sum {ι : Type*} {S : Finset ι} {f : ι → X → 𝓞 K}
    (h : ∀ i ∈ S, Fits (f i) w) (hu : S.card ≤ exp u) :
    Fits (∑ i ∈ S, f i) (w+u) := by
  intro x
  rw [Finset.sum_apply, exp_add, mul_comm]
  exact (SmallAt.sum_le (fun i hi => h i hi x)).mono
    (mul_le_mul_of_nonneg_right hu (exp_pos _).le)

end Fits

lemma log_card_range_le [Nonempty X] {f : X → 𝓞 K} {r : ℝ}
    (h : ∀ x, SmallAt (f x) r) :
    log (Nat.card (Set.range f)) ≤ log (Nat.card (Ball K r)) := by
  have hf : Set.range f ⊆ Ball K r := by rintro _ ⟨x,rfl⟩; exact h x
  have hinj := Set.inclusion_injective hf
  have := Finite.of_injective _ hinj
  exact log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ hinj))

lemma Fits.log_card [Nonempty X] {f : X → 𝓞 K} {w : ℝ} (hf : Fits f w) (hw : 0 ≤ w) :
    log (Nat.card (Set.range f)) ≤ K.d * (w+2) := by
  refine (log_card_range_le hf).trans (log_card_ball_le (exp_pos _).le ?_)
  rw [exp_add]
  calc
    _ ≤ exp w * (2+1) := by
      rw [mul_add,mul_one,mul_comm 2]
      exact add_le_add le_rfl (one_le_exp_iff.mpr hw)
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos _).le

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse
