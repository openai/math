module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Score.Damping
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Frame
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Tuning synthesis geometry

Working horizon T. Resolution P=exp(3T), mesh log resolution 4P.
Capture exp(2T) digits (rounding up).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open Angular Tiles Filter
variable {S : Song K}

abbrev Score.tempo (C : Score S) (m : ℕ) (T : ℝ) : Tempo := ⟨S.n, C.r, m, T⟩

def precision (T : ℝ) : ℝ := exp (3*T)

def digits (T : ℝ) : ℕ := ⌈exp (2*T)⌉₊

structure Meter (C : Score S) (m : ℕ) (T : ℝ) : Prop where
  huge : 10^30 ≤ m
  n : S.n ≤ m
  r : C.r ≤ m
  one : 1 ≤ T
  horizon : T ≤ (C.tempo m T).horizon
  window : C.d * (4*(C.tempo m T).horizon) ≤ (C.tempo m T).L
  small : (C.tempo m T).L ≤ precision T
  tone : Tone.Bounded C.O.ω (C.tempo m T).L
  cover (p : (C.tempo m T).Plan) : p.N ∣ 5^digits T
  move (p : (C.tempo m T).Plan) :
    exp (C.tempo m T).L * ((√S.n+1)*(exp (-(precision T)) + exp (-(precision T)))) ≤
      1 / (p.n : ℝ)^2
  branch (p : (C.tempo m T).Plan) :
    ∃ M : ℝ, p.n ≤ M ∧ exp (C.tempo m T).L ≤ M ∧
      exp (-(precision T)) * (2*M^3) ≤ 1

namespace Meter

open Analysis.Langlands

private lemma cover_aux {c : Tempo} (p : c.Plan) (ht : 1 ≤ c.T) :
    p.N ∣ 5 ^ digits c.T := by
  obtain ⟨k, hk⟩ := p.ok.power
  have h := p.ok.max
  rw [hk, Nat.cast_pow, Nat.cast_ofNat, log_pow] at h
  rw [hk]
  refine pow_dvd_pow _ ?_
  have hJ : 1 ≤ (p.J : ℝ) := by exact_mod_cast p.ok.nonempty
  have hlog : 1 ≤ log 5 := (le_log_iff_exp_le (by norm_num)).mpr (by
    growth)
  have : (k : ℝ) ≤ (digits c.T : ℝ) := by
    refine le_trans ?_ (Nat.le_ceil (exp (2*c.T)))
    calc
      _ ≤ p.J * (k * log 5) := by
        simpa using (show 1*((k : ℝ)*1) ≤ _ from by gcongr)
      _ ≤ _ := h.trans (exp_le_exp.mpr (by linarith))
  exact_mod_cast this

private lemma scales (a b : ℝ) :
    ∀ᶠ T : ℝ in atTop, a*T ≤ exp T ∧ exp T ≤ precision T ∧
      exp (-precision T) * (2 * exp (exp T)^3) ≤ 1 ∧
      exp (a*T) * ((√b+1)*(exp (-precision T)+exp (-precision T))) ≤
        1 / exp (exp T)^2 := by
  apply Growth.atTopReal
  intro U _ h
  unfold precision
  rw [eventually_and, eventually_and, eventually_and]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> growth [h]

private lemma grid {c : Tempo} (p : c.Plan) : (p.n : ℝ) ≤ exp (exp c.T) :=
  (log_le_iff_le_exp (by exact_mod_cast NeZero.pos p.n)).mp p.ok.ymax

lemma eventually (C : Score S) : ∀ᶠ m in atTop, ∀ᶠ T in atTop, Meter C m T := by
  filter_upwards [eventually_ge_atTop (10^30), eventually_ge_atTop S.n,
    eventually_ge_atTop C.r, eventually_ge_atTop C.d] with m hm hn hr hd
  have htone : ∀ᶠ T : ℝ in atTop, Tone.Bounded C.O.ω (C.tempo m T).L := by
    unfold Tone.Bounded; rw [eventually_all]
    intro i; rw [eventually_all]
    intro j
    change ∀ᶠ T : ℝ in atTop, ‖C.O.ω i j‖ ≤ exp (m^30*T)
    exact (tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by growth [hm]))).eventually (eventually_ge_atTop _)
  filter_upwards [scales (m^30) S.n, eventually_ge_atTop 1, htone] with
    T hs ht tn
  obtain ⟨hL, hP, hB, hM⟩ := hs
  refine ⟨hm, hn, hr, ht, ?_, ?_, hL.trans hP, tn, fun p => cover_aux p ht, fun p => ?_,
    fun p => ⟨_, grid p, exp_le_exp.mpr hL, hB⟩⟩
  · change T ≤ 10^9 * (m^10*T)
    growth [hm, ht]
  · change C.d * (4*(10^9*(m^10*T))) ≤ (m : ℝ)^30*T
    growth [hm, hd, ht]
  · refine hM.trans ?_
    have : 0 < (p.n : ℝ) := by exact_mod_cast NeZero.pos p.n
    gcongr
    exact grid p

variable {C : Score S} {m : ℕ} {T : ℝ}
  (h : Meter C m T)
include h

lemma large : 10 ≤ m := le_trans (by norm_num) h.huge

lemma length : 0 ≤ (C.tempo m T).L := by
  change 0 ≤ (m : ℝ)^30*T
  have := zero_lt_one.trans_le h.one
  positivity

lemma p_large : 1 ≤ precision T := one_le_exp (by linarith [h.one])

lemma fits {b : Band} (hb : Stage.FitsBand T b) :
    Stage.FitsBand (C.tempo m T).horizon b :=
  { hb with
    time := hb.time.trans h.horizon
    mass := hb.mass.trans h.horizon
    width := (exp_le_exp.mpr (neg_le_neg h.horizon)).trans hb.width }

lemma time {b : Band} (hb : Stage.FitsBand (C.tempo m T).horizon b)
    {t : ℝ} (ht : t ∈ b.times) : |t| ≤ 2*(C.tempo m T).horizon := by
  obtain ⟨ht1, ht2⟩ := ht
  obtain ⟨ha, hb'⟩ := abs_le.mp hb.time
  rw [abs_le]
  constructor <;> linarith [hb.ws, h.one.trans h.horizon]

lemma rate {t : ℝ} (ht : |t| ≤ 2*(C.tempo m T).horizon) :
    C.d*|t| ≤ (C.tempo m T).L :=
  (mul_le_mul_of_nonneg_left
    (ht.trans (by linarith [h.one.trans h.horizon])) (by positivity)).trans h.window

end Meter

lemma tendsto_precision : Tendsto precision atTop atTop :=
  tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
