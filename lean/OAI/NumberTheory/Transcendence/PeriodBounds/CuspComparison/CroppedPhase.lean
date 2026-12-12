module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.RepeatedProducts
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.InitialDepth
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.FrameNorms
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.BandReadings

/-! # Growing seeds and examining extensions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena MeasureTheory Filter
open scoped unitInterval NNReal Topology

variable [Digit]

open StateSpace

variable {ι : Type} {k : ℝ} {B : DigitBand ι}

def crop (e : dark ι k ≤ B) (x : Labels B) : Labels (dark ι k) :=
  let a := (B.cut (dark ι k).lo).split x
  ((DigitBand.finish e).split a.2).1

lemma cropped (e : dark ι k ≤ B) (x : Labels B) :
    let a := (B.cut (dark ι k).lo).split x
    let b := (DigitBand.finish e).split a.2
    (∀ i, coarse x i = (b.2 i).val) ∧
      ∀ i, |fracVec x i - fracVec (crop e x) i| ≤ tick (-(depth k:ℤ)) := by
  intro a b
  have calc1 (i) := block_split B e (i := i) rfl a.1 b.1 b.2
  have e₁ (i) : a.1.xy i + (b.1.xy i + b.2.xy i) = x.xy i := by
    change a.1.xy i + (b.1.xy + b.2.xy) i = _
    rw [show b.1.xy + b.2.xy = a.2.xy from (DigitBand.finish e).split_xy a.2]
    exact congrFun ((B.cut _).split_xy x) i
  simp only [e₁] at calc1
  refine ⟨fun i => (calc1 i).2.1, fun i => ?_⟩
  have h : b.1.xy i ∈ Set.Ico (0:ℝ) 1 := by
    refine ⟨Word.xy_nonneg _,?_⟩
    rw [← tick_zero]
    exact Word.xy_lt _
  rw [fracVec, fracVec, show crop e x = b.1 from rfl, (calc1 i).1,
    Int.fract_eq_self.mpr h, add_sub_cancel_right,
    abs_of_nonneg (show 0 ≤ a.1.xy i from Word.xy_nonneg _)]
  exact (calc1 i).2.2.le

lemma crop_exp (k : ℝ) :
    tick (-(depth k:ℤ)) ≤ Real.exp (-k) := by
  rw [tick_neg, tick_nat, Real.exp_neg]
  rw [← one_div, ← one_div]
  refine one_div_le_one_div_of_le ?_ ?_
  · exact Real.exp_pos k
  · have hd : (2:ℝ) ≤ Digit.val := by exact_mod_cast Digit.prime.two_le
    have : (1:ℝ)/4 ≤ Real.log Digit.val :=
      le_trans (by linarith [Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)])
        (Real.log_le_log (by norm_num) hd)
    rw [← Real.log_le_log_iff (Real.exp_pos _) (by positivity), Real.log_exp, Real.log_pow]
    nlinarith [show 4 * k ≤ depth k from Nat.le_ceil _]

variable {A : Arena} {t : Therm}

variable [Fintype ι] [Fold A]

namespace Meter.Laws

variable {m : Meter A} {toll : ℝ → ℝ}
    (L : Laws m k toll)
include L

lemma crop_eq (t : Therm) (v : DepthState A ι k) (e : dark ι k ≤ B)
    (z : Labels (dark ι k) → ℂ) {Q : Type} [Alphabet Q] (w : Q → ℂ) :
    m.fee t.u (rawOn t v B) (tone (z ∘ crop e) w) = m.fee t.u v (tone z w) := by
  rw [rawOn, dite_eq_left e, DigitBand.grow]
  unfold DigitBand.Parts.splice
  rw [L.toneRun]
  simp only [Function.comp_def, crop, Equiv.apply_symm_apply]
  rw [L.toneRight _ _ _ (fun x => z ((DigitBand.finish e).split x).1), L.toneRun]
  simp only [Function.comp_def, Equiv.apply_symm_apply]
  rw [L.toneLeft]

end Meter.Laws

section
variable [FlagInterpolation A] {v : DepthState A ι k}

lemma lit_raw [HeatFacts] (hv : Heats t v) (e : dark ι k ≤ B) :
    Lit t coarse (rawOn t v B) := by
  have h : rawOn t v B ∈ (fun w : DepthState A ι k => rawOn t w B) '' {w | Heats t w} :=
    ⟨_,hv,rfl⟩
  rw [rawOn_heats e] at h
  intro _ c g w sub
  apply h _ c g w
  rintro _ ⟨Y,f,rfl⟩
  apply sub
  refine ⟨_,DigitBand.focusHead e f,fun x y h => funext (fun i => ?_), rfl⟩
  rw [(cropped e x).1, (cropped e y).1]
  exact congrArg (fun p => ((p.2 i).val:ℤ)) h

open AmbientSpace
variable [AmbientFacts]

lemma raw_dark (t : Therm) (v : DepthState A ι k) :
    rawOn t v (dark ι k) = v :=
  (isometry_embed (t := t) (dark ι k)).injective (by rw [rawOn, dite_eq_left le_rfl, embed_grow])

lemma toSeed (m : Meter A) {q : Query ι} {C : ℝ}
    (hv : Heats t v) (ticket : Ticket t k v C)
    (cal : m.Quiet t.u v (ask q) 2 C) :
    Seed m t k q v C :=
  ⟨hv, ticket, fun Q _ w hw bd => ⟨_,le_rfl, by rw [raw_dark]; exact cal Q w hw bd⟩⟩

lemma Ticket.grow {C : ℝ} (h : Ticket t k v C) (e : dark ι k ≤ B) :
    Ticket t k (rawOn t v B) C := by
  have hd : (dark ι k).lo ≤ 0 := fun _ => neg_nonpos.mpr (Int.natCast_nonneg _)
  have lo : B.lo ≤ 0 := fun i => (e i).1.trans (hd i)
  have hi : 0 ≤ B.hi := fun i => (e i).2
  rw [rawOn, dite_eq_left e]
  constructor
  · rw [← length_embed lo hi, embed_grow, length_embed hd le_rfl]
    exact h.length
  · rw [← (isometry_embed (t := t) B).dist_eq, embed_grow, DigitBand.step,
      ← steps_embed (fun _ => 0) lo hi, steps_embed (fun _ => 0) hd le_rfl, (isometry_embed _).dist_eq]
    exact h.sq

end

def flareLimit (t : Therm) (r : ℝ) := max (max (-t.l) t.u) (2 * r)

def sparkFee (toll : ℝ → ℝ) (t : Therm) (r C : ℝ) := C + 2 * toll (flareLimit t r)

def kindleFee (toll : ℝ → ℝ) (t : Therm) (r C d : ℝ) :=
  tax t (max 0 d) r + 2 * sparkFee toll t r C

variable [FlagInterpolation A] [HeatFacts]
variable {v : DepthState A ι k} {q : Query ι} {r C : ℝ}

namespace Meter.Laws
variable {m : Meter A} {toll : ℝ → ℝ} (L : Laws m k toll)
include L

lemma compare_dark (hv : Heats t v)
    (hr : 1 ≤ r) (hq : ‖q‖ ≤ r)
    (e : dark ι k ≤ B)
    {Q : Type} [Alphabet Q] {w : Q → ℂ} (sw : EvenList w) (hw : ∀ i, ‖w i‖ ≤ 2) :
    dist (m.fee t.u (rawOn t v B) (tone (ask q) w)) (m.fee t.u v (tone (ask q) w)) ≤
      toll (flareLimit t r) := by
  rw [← L.crop_eq _ _ e]
  apply (L.toneDistance ..).trans
  apply L.shine (lit_raw hv e)
  intro Z f _
  let z := ask q - ask q ∘ crop e
  have rp : 0 < r := by positivity
  rw [show tone z w = tone (fun x => z x / r) (fun i => r * w i) by
    funext x i; have : (r:ℂ) ≠ 0 := by exact_mod_cast rp.ne'
    rw [tone, tone]; field_simp]
  have h2 : 2*r ≤ flareLimit t r := le_max_right ..
  apply L.tiny (by linarith) t.le
  · rw [neg_le]; exact (le_max_left ..).trans (le_max_left ..)
  · exact (le_max_right ..).trans (le_max_left ..)
  · obtain ⟨p,hp⟩ := sw
    exact ⟨p,by simp [hp]⟩
  · intro i
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg rp.le]
    exact (mul_comm ..).trans_le ((mul_le_mul_of_nonneg_right (hw i) rp.le).trans h2)
  · intro x
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg rp.le, div_le_iff₀ rp, mul_comm]
    change ‖q _ - q _‖ ≤ _
    rw [← map_sub]
    apply (q.le_opNorm ..).trans
    gcongr
    refine le_trans ?_ (crop_exp k)
    apply (pi_norm_le_iff_of_nonneg (tick_pos _).le).mpr
    exact (cropped e x).2

lemma spark (hr : 1 ≤ r) (hq : ‖q‖ ≤ r) (s : Seed m t k q v C)
    (e : dark ι k ≤ B) :
    m.Quiet t.u (rawOn t v B) (ask q) 2 (sparkFee toll t r C) := by
  intro Q _ w sw hw
  obtain ⟨B',e',h⟩ := s.asks Q w sw hw
  have h1 := L.compare_dark s.heats hr hq e sw hw
  have h2 := L.compare_dark s.heats hr hq e' sw hw
  rw [Real.dist_eq, abs_le] at h1 h2
  unfold sparkFee
  linarith [h1.2,h2.1]

theorem kindle [AmbientSpace.AmbientFacts] (hr : 1 ≤ r) (hq : ‖q‖ ≤ r)
    (s : Seed m t k q v C) :
    Kindle m t k q v C (kindleFee toll t r C) := by
  have heat (B) (e : dark ι k ≤ B) (d : ℝ) :
      m.Calm t.u (rawOn t v B) (ask q) d (kindleFee toll t r C d) :=
    (L.deep (lit_raw s.heats e) (le_max_left 0 d) (by positivity)
      (fun x => (norm_ask q x).trans hq) (L.spark hr hq s e)).mono (le_max_right ..) le_rfl
  exact ⟨s, by
    rw [← raw_dark t v]
    exact ⟨lower_rawOn s.heats _, heat _ le_rfl⟩,
    fun _ e => ⟨lower_rawOn s.heats _, s.ticket.grow e, heat _ e⟩⟩

end Meter.Laws
end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison
