module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Scale
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Mixer
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Bohr

/-!
# Bohr shifts of pair and cross
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


abbrev fog : Filter ℝ := bohrSpacing

def waveNote (F G : Score L) (i : Mode L) (t : ℝ) : ℂ :=
  ⟪mark (i,t) F,mark (i,t) G⟫_ℂ

lemma Fine.note {G : Score L} (h : Fine G) (F : Score L) (i : Mode L)
    (μ : Measure ℝ) [μ.HasTemperateGrowth] :
    Integrable (waveNote F G i) μ :=
  (h.quick_inner F i).integrable
    ((continuous_mark ..).inner (continuous_mark ..)).aestronglyMeasurable

lemma waveNote_shift (F G : Score L) (i : Mode L) (t r) :
    waveNote F (shift r G) i t = timeChar t (ofAdd r) * waveNote F G i t := by
  rw [waveNote, mark_shift, inner_smul_right]
  rfl

namespace Corona

variable (s : Corona L) (F : Score L) {G : Score L} {T : Finset (Mode L)}

def listen (G : Score L) (i : Mode L) : ℝ :=
  (∫ t, waveNote F G i t ∂s.M i).re / (4*π)

lemma listen_eq (hg : Fine G) (i) :
    s.listen F G i = ∑' t, s.atom (sample F) (sample G) (i,t) := by
  have hi := hg.note F i (s.M i)
  rw [listen, ← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hi]
  exact (s.hasSum_fiber hi.re).tsum_eq.symm

lemma pair_sum (hg : Fine G) (hb : Banded G T) :
    s.pair F G = ∑ i ∈ T, s.listen F G i := by
  simp_rw [s.listen_eq F hg]
  rw [pair,ratio,(s.summable_atoms F hg).tsum_prod,tsum_eq_sum]
  intro i hi
  simp [atom,sample_eq,fun t => hb.out (p := (i,t)) hi]

lemma spacing_pair (hg : Fine G) (d : ℝ) :
    Tendsto (fun r => s.pair F (shift (d*r) G)) fog (𝓝 (s.pair F G)) := by
  obtain ⟨T,hb⟩ := hg.band
  simp_rw [s.pair_sum F (hg.shift _) (hb.shift _),s.pair_sum F hg hb]
  apply tendsto_finsetSum
  intro i _
  simp only [listen,waveNote_shift]
  exact (Complex.continuous_re.continuousAt.tendsto.comp
    (spacing_pure (s.pure i) d (hg.note ..))).div_const _

lemma note_cross (hg : Fine G) (i : Mode L) :
    (s.cross F (i.cut G)).re =
      2 * (((∫ t, waveNote F G i t ∂s.light i) -
            (∫ t, waveNote F G i t ∂s.dark i)).re / (4*π)) := by
  have h := (s.signed i).represents _ (hg.smooth F i) (tune_compact ..)
  simp_rw [angFT_tune_cut] at h
  unfold waveNote
  rw [s.tune_kernel,h]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat]
  field_simp; ring

lemma spacing_cross (hg : Fine G) {d : ℝ} (hd : d ≠ 0) :
    Tendsto (fun r => (s.cross F (shift (d*r) G)).re) fog (𝓝 (2*s.pair F G)) := by
  obtain ⟨T,hb⟩ := hg.band
  have he (Z : Score L) (hz : Banded Z T) :
      (s.cross F Z).re = ∑ i ∈ T, (s.cross F (i.cut Z)).re := by
    conv => lhs; rw [←hz.eq,s.cross_sum]
    exact map_sum Complex.reCLM _ _
  simp_rw [he _ (hb.shift _),s.pair_sum F hg hb, Finset.mul_sum]
  apply tendsto_finsetSum
  intro i _
  have ht := (spacing_purePoint hd (hg.note F i (s.light i))).sub
    (spacing_diffuse hd (hg.note F i (s.dark i)))
  rw [sub_zero] at ht
  simp_rw [s.note_cross F (hg.shift _),waveNote_shift]
  exact tendsto_const_nhds.mul
    ((Complex.continuous_re.continuousAt.tendsto.comp ht).div_const _)

end Corona

namespace Apart

variable {F G H : Score L}

lemma symm (h : Apart F G) : Apart G F := fun x => by rw [mul_comm,h]

lemma add_right (h : Apart F G) (k : Apart F H) : Apart F (G+H) :=
  fun x => by rw [Reading.coe_add,Pi.add_apply,mul_add,h,k,add_zero]

lemma shift (h : Apart F G) (t) : Apart (shift t F) (shift t G) := fun _ => h _

end Apart

lemma apart_far (F G : Score L) : ∃ c, ∀ t, c < |t| → Apart F (shift t G) := by
  obtain ⟨a,h⟩ := low F
  obtain ⟨b,k⟩ := low G
  refine ⟨a+b,fun t ht p => ?_⟩
  rw [shift_apply]
  by_contra hn
  have hu := h _ (left_ne_zero_of_mul hn)
  have hv := k _ (right_ne_zero_of_mul hn)
  simp [jump] at hu hv
  rcases lt_abs.mp ht with e|e <;> linarith

lemma spacing_apart (F G : Score L) {d : ℝ} (hd : d ≠ 0) :
    ∀ᶠ r in fog, Apart F (shift (d*r) G) := by
  obtain ⟨c,h⟩ := apart_far F G
  filter_upwards [(eventually_gt_atTop (c/|d|)).filter_mono spacing_atTop] with r hr
  exact h _ (by rw [abs_mul,← div_lt_iff₀' (abs_pos.mpr hd)]; exact hr.trans_le (le_abs_self _))

/-- Half of energy completion: a variational inequality with any fine probe. -/
lemma Corona.variational (s : Corona L) {F G : Score L} (hf : Sunny F) (hg : Sunny G)
    (h₁ : s.price F ≠ ∞) (h₂ : s.price G ≠ ∞) (k : Fine G) :
    0 ≤ s.fee F + s.fee G + 2*s.pair F G := by
  apply ge_of_tendsto (tendsto_const_nhds.add (s.spacing_cross F k one_ne_zero))
  filter_upwards [spacing_apart F G one_ne_zero] with r hr
  rw [← s.fee_shift hg (1*r)]
  exact (s.fee_pos _).trans (s.fee_add hf (hg.shift _) hr h₁ (by rwa [s.price_shift hg]))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
