module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Ring

/-!
# Optical image operations

Frame/Fits operations, vertical cuts, slides in radius and precision
changes. A slide by d reduces energy by factor exp(-d).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open Analysis.Langlands.Square MeasureTheory Filter Set

variable {f g : Image} {I : Set ℝ} {m : Mode} {w b d t : ℝ}

/-! ## Vertical dropping -/

lemma peel_nonneg (t) (f) (x) : 0 ≤ peel t f x := le_max_right ..

lemma fade_nonneg (d) (f) (x) : 0 ≤ fade d f x := le_max_right ..

lemma Frame.peel_le (h : Frame f) (ht : 0 ≤ t) : peel t f ≤ᵐ[rays] f :=
  h.nonneg.mono fun _ hx => max_le (sub_le_self _ ht) hx

lemma Frame.fade_le (h : Frame f) (hd : 0 ≤ d) : fade d f ≤ᵐ[rays] f :=
  h.nonneg.mono fun _ hx => max_le (sub_le_self _ (div_nonneg hd (radius_pos _).le)) hx

lemma Frame.peel (h : Frame f) (ht : 0 ≤ t) : Frame (peel t f) :=
  h.of_le ((h.meas.sub_const _).max aemeasurable_const)
    (Eventually.of_forall (peel_nonneg _ _)) (h.peel_le ht)

lemma Frame.fade (h : Frame f) (hd : 0 ≤ d) : Frame (fade d f) :=
  h.of_le ((h.meas.sub (aemeasurable_const.div
    continuous_radius.aemeasurable)).max aemeasurable_const)
    (Eventually.of_forall (fade_nonneg _ _)) (h.fade_le hd)

lemma Fits.peel (h : Fits m w b f) (ht : 0 ≤ t) : Fits m w b (peel t f) :=
  h.of_le (h.toFrame.peel ht) (h.peel_le ht)

lemma Fits.fade (h : Fits m w b f) (hd : 0 ≤ d) : Fits m w b (fade d f) :=
  h.of_le (h.toFrame.fade hd) (h.fade_le hd)

lemma Fits.spend (h : Fits m w b f) (p : ℕ) [Fact p.Prime] (hd : 0 ≤ d) :
    Fits m w b (spend m p d f) := by
  cases m with
  | base =>
    exact h.fade (mul_nonneg hd
      (Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))).le)
  | zoom =>
    rw [MT.spend]
    split
    · exact h
    · exact h.of_le frame_zero h.nonneg

lemma Frame.peel0 (h : Frame f) : MT.peel 0 f =ᵐ[rays] f :=
  h.nonneg.mono fun _ hx => by rw [MT.peel,sub_zero,max_eq_left hx]

lemma Frame.fade0 (h : Frame f) : MT.fade 0 f =ᵐ[rays] f :=
  h.nonneg.mono fun _ hx => by rw [MT.fade,zero_div,sub_zero,max_eq_left hx]

lemma TopLE.peel_eq (h : TopLE f t) : peel t f =ᵐ[rays] 0 :=
  h.mono fun _ hx => max_eq_right (sub_nonpos.mpr hx)

lemma EnergyLE.fade_eq (h : EnergyLE f d) : fade d f =ᵐ[rays] 0 :=
  h.mono fun _ hx => max_eq_right (sub_nonpos.mpr ((le_div_iff₀' (radius_pos _)).mpr hx))

lemma peel_peel (ht : 0 ≤ t) (t') (f) : peel t (peel t' f) = peel (t+t') f := by
  ext x
  simp only [peel]
  grind

lemma fade_fade (hd : 0 ≤ d) (d') (f) : fade d (fade d' f) = fade (d+d') f := by
  ext x
  rw [fade,fade,fade,add_div]
  have := div_nonneg hd (radius_pos x).le
  grind

/-! ## Sliding the log radius -/

/-- Change of coordinates used in slide; subtract d. -/
def back (d : ℝ) : Xi ≃ᵐ Xi := by
  exact MeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
    (MeasurableEquiv.subRight d)

variable (d)

lemma back_apply (x : Xi) : back d x = (x.1,x.2-d) := rfl

lemma radius_back (x : Xi) : radius (back d x) = Real.exp d * radius x := by
  simp only [radius,back_apply,neg_sub,Real.exp_sub,Real.exp_neg,div_eq_mul_inv]

lemma mp_back : MeasurePreserving (back d) rays rays :=
  (MeasurePreserving.id ω).prod (measurePreserving_sub_right volume d)

lemma ae_back {P : Xi → Prop} (h : ∀ᵐ x ∂rays, P x) :
    ∀ᵐ x ∂rays, P (back d x) :=
  (mp_back d).quasiMeasurePreserving.ae h

lemma slide_apply (f : Image) (x) : slide d f x = f (back d x) := rfl

lemma integral_slide (f) : ∫ x, slide d f x ∂rays = ∫ x, f x ∂rays :=
  (mp_back d).integral_comp (back d).measurableEmbedding f

lemma slide_congr (h : f =ᵐ[rays] g) : slide d f =ᵐ[rays] slide d g :=
  ae_back d (P := fun x => f x = g x) h

lemma slide_mono (h : f ≤ᵐ[rays] g) : slide d f ≤ᵐ[rays] slide d g :=
  ae_back d (P := fun x => f x ≤ g x) h

@[simp]
lemma slide_zero (f) : slide 0 f = f := by ext; simp [slide]

lemma slide_slide (t) (f) : slide d (slide t f) = slide (d+t) f := by
  ext; simp [slide,sub_sub]

lemma slide_peel (t) (f) : slide d (peel t f) = peel t (slide d f) := rfl

lemma slide_fade (t) (f) : slide d (fade t f) = fade (t / Real.exp d) (slide d f) := by
  ext x
  rw [slide_apply,fade,radius_back,fade,slide_apply]
  rw [div_mul_eq_div_div]

lemma TopLE.slide (h : TopLE f t) : TopLE (slide d f) t :=
  ae_back d (P := fun x => f x ≤ t) h

lemma InBand.slide (h : InBand f I) : InBand (slide d f) {x | x-d ∈ I} :=
  ae_back d (P := fun x => f x ≠ 0 → x.2 ∈ I) h

lemma InBand.slide_Icc {a b} (h : InBand f (Icc a b)) :
    InBand (MT.slide d f) (Icc (a+d) (b+d)) :=
  (h.slide d).widen fun _ hx => ⟨add_le_of_le_sub_right hx.1, sub_le_iff_le_add.mp hx.2⟩

lemma Narrow.translate (h : Narrow w I) : Narrow w {x | x-d ∈ I} := by
  obtain ⟨a,ha⟩ := h
  refine ⟨a+d, fun x hx => ?_⟩
  have h' := ha hx
  change a ≤ x-d ∧ x-d ≤ a+w at h'
  exact ⟨by linarith [h'.1],by linarith [h'.2]⟩

lemma EnergyLE.slide (h : EnergyLE f t) : EnergyLE (slide d f) (t / Real.exp d) := by
  filter_upwards [ae_back d h] with x hx
  rwa [le_div_iff₀' (Real.exp_pos _),← mul_assoc,← radius_back,slide_apply]

lemma Frame.slide (h : Frame f) : Frame (slide d f) := by
  obtain ⟨_,_,hi⟩ := h.support
  exact ⟨h.reg.comp_measurePreserving (mp_back d),ae_back d (P := fun x => 0 ≤ f x) h.nonneg,
    _,_,hi.slide_Icc d⟩

lemma Mask.slide (h : Mask f I) : Mask (slide d f) {x | x-d ∈ I} :=
  ⟨h.toFrame.slide d,h.band.slide d⟩

lemma Fits.slide (h : Fits m w b f) : Fits m w (b / Real.exp d) (slide d f) := by
  obtain ⟨_,hn,hi⟩ := h.narrow
  exact ⟨h.toFrame.slide d,⟨_,hn.translate d,hi.slide d⟩,fun u => (h.energy u).slide d⟩

variable {d}

lemma Fits.slide_pos (h : Fits m w b f) (hd : 0 ≤ d) (hb : 0 ≤ b) :
    Fits m w b (MT.slide d f) :=
  (h.slide d).mono le_rfl (div_le_self hb (Real.one_le_exp hd))

lemma Fits.smul (h : Fits m w b f) {c : ℝ} (hc : 0 ≤ c) :
    Fits m w (c*b) (c • f) := by
  obtain ⟨_,hn,hi⟩ := h.narrow
  exact ⟨h.toFrame.smul hc,⟨_,hn,hi.smul c⟩, fun u => (h.energy u).smul hc⟩

lemma Fits.scale (h : Fits m w b f) {c : ℝ} (hc : c ∈ Icc 0 1) :
    Fits m w b (c • f) :=
  h.of_le (h.toFrame.smul hc.1) (h.nonneg.mono fun _ hx => mul_le_of_le_one_left hx hc.2)

/-! ## Budgets under stack operations -/

variable (p : ℕ) [Fact p.Prime]

lemma log_prime_pos : 0 < Real.log p :=
  Real.log_pos (Nat.one_lt_cast.mpr (Nat.Prime.one_lt Fact.out))

lemma depthBudget_nonneg (n : ℕ) : 0 ≤ depthBudget p n :=
  mul_nonneg (Nat.cast_nonneg _) (log_prime_pos p).le

lemma depthBudget_pos {n : ℕ} (hn : 0 < n) : 0 < depthBudget p n :=
  mul_pos (Nat.cast_pos.mpr hn) (log_prime_pos p)

lemma depthBudget_mono : Monotone (depthBudget p) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (log_prime_pos p).le

lemma stackBudget_pos (l : ℕ) : 0 < stackBudget p l := by
  have hp := (Nat.Prime.pos Fact.out : 0 < p)
  have hl := log_prime_pos p
  unfold stackBudget
  positivity

lemma stackBudget_one : stackBudget p 1 = depthBudget p 1 := by
  have hp : (p:ℝ) ≠ 0 := by exact_mod_cast (Nat.Prime.ne_zero Fact.out : p ≠ 0)
  simp [stackBudget, depthBudget, hp]

lemma stackBudget_anti : Antitone (stackBudget p) := by
  have hp : 1 < (p:ℝ) := by exact_mod_cast (Nat.Prime.one_lt Fact.out : 1 < p)
  intro i j h
  exact div_le_div_of_nonneg_left (mul_nonneg (by positivity) (log_prime_pos p).le)
    (by positivity) (pow_le_pow_right₀ hp.le h)

variable {p} {k l : ℕ}

lemma WFit.truncate {A : Sample p 1} (hf : WFit m A l f) (h : k ≤ l) :
    WFit m A k f :=
  hf.mono le_rfl (stackBudget_anti p h)

lemma WFit.move {A : Sample p 1} (hf : WFit m A k f) (l : ℕ) :
    WFit m A l (slide (((l:ℝ) - k) * Real.log p) f) := by
  refine (hf.slide _).mono le_rfl (le_of_eq ?_)
  have hp := (Nat.Prime.pos Fact.out : 0 < p)
  rw [sub_mul,Real.exp_sub,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_log (by positivity)]
  unfold stackBudget
  field_simp

lemma WFit.shift {A : Sample p 1} (hf : WFit m A l f) (h : k ≤ l) :
    WFit m A k (slide (-((l-k : ℕ)*Real.log p)) f) := by
  rw [Nat.cast_sub h, ← neg_mul, neg_sub]
  exact hf.move k

lemma wFit_one (A : Sample p 1) : WFit m A 1 f ↔ OFit m A f := by
  simp [WFit,OFit,stackBudget_one]

lemma OFit.frob {A : Sample p k} (hf : OFit m A f) (j : ℕ) :
    OFit m A (slide (j*Real.log p) f) :=
  hf.slide_pos (mul_nonneg (by positivity) (log_prime_pos p).le) (depthBudget_nonneg ..)

lemma WFit.frob {A : Sample p 1} (hf : WFit m A l f) (j : ℕ) :
    WFit m A l (slide (j*Real.log p) f) :=
  hf.slide_pos (mul_nonneg (by positivity) (log_prime_pos p).le) (stackBudget_pos ..).le

lemma OFit.incl {A C : Sample p k} (hf : OFit m A f) (h : A ≤ C) :
    OFit m C f :=
  hf.mono (Sample.width_mono h) le_rfl

lemma WFit.incl {A C : Sample p 1} (hf : WFit m A l f) (h : A ≤ C) :
    WFit m C l f :=
  hf.mono (Sample.width_mono h) le_rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.MT

