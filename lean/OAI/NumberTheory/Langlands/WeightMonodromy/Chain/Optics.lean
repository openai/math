module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Bend
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.OpticAPI
public import OAI.NumberTheory.Langlands.EN.Em.Lattice
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Optical calculations for the chain experiment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set
open Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}
  {f g : Image} {s : Set Angle} {I : Set ℝ} {c : ℝ} {A : Sample p 0}

lemma fit_mask (hf : Mask f I) (hi : Narrow A.width I) :
    OFit .zoom A f :=
  .of_mask hf hi (by rintro ⟨⟩)

lemma fit_zero : OFit .zoom A 0 :=
  fit_mask (mask_zero _) ⟨0,empty_subset _⟩

lemma mask_rect (hs : MeasurableSet s) (hi : MeasurableSet I)
    {d} (hn : Narrow d I) (hc : 0 ≤ c) : Mask (rect s I c) I := by
  refine mask_of_memLp hn ((memLp_top_const c).indicator (hs.prod hi))
    (Eventually.of_forall (indicator_nonneg (fun _ _ => hc))) ?_
  exact Eventually.of_forall (fun x hx => by_contra (fun hz =>
    hx (indicator_of_notMem (show x ∉ s ×ˢ I from fun h => hz h.2) _)))

lemma integral_rect (hs : MeasurableSet s) (hi : MeasurableSet I) (c : ℝ) :
    (∫ x, rect s I c x ∂rays) = ω.real s * volume.real I * c := by
  rw [rect,integral_indicator (hs.prod hi), setIntegral_const, smul_eq_mul,
    Measure.real,rays,Measure.prod_prod,ENNReal.toReal_mul]
  rfl

lemma rect_sq (s I c x) : rect s I c x ^2 = rect s I (c^2) x := by
  unfold rect; by_cases h : x ∈ s ×ˢ I
  · rw [indicator_of_mem h,indicator_of_mem h]
  · rw [indicator_of_notMem h,indicator_of_notMem h]; ring

lemma integrable_rect (hs : MeasurableSet s) (hi : MeasurableSet I)
    {d} (hn : Narrow d I) (c : ℝ) : Integrable (rect s I c) rays := by
  obtain ⟨a,h⟩ := hn
  apply (integrable_indicator_iff (hs.prod hi)).mpr
  refine integrableOn_const ?_
  rw [rays,Measure.prod_prod]
  exact (ENNReal.mul_lt_top (measure_lt_top ..)
    (lt_of_le_of_lt (measure_mono h) (by simp))).ne

section

variable (O) [O.OK]

lemma plain_lon (hf : OFit .zoom A f) :
    lon (O.plain A f).state = ∫ x, f x ∂rays := by
  rw [(O.laws.glass_plain A).lon_eq hf, Nat.cast_one, one_mul]

lemma plain_cap (hf : OFit .zoom A f) (δ : ℝ) :
    cap δ (O.plain A f) =
      (∫ x, f x ∂rays) + δ * ∫ x, (f x)^2 ∂rays := by
  obtain ⟨_,hn,hb⟩ := hf.narrow
  have h := (O.laws.glass_plain A).dist_sq hf fit_zero (hf.sup fit_zero hn hb (inBand_zero _))
  rw [(O.laws.glass_plain A).zero, ← Em.dist_state] at h
  rw [cap,cost,plain_lon O hf,show (0 : State B.geo _) = (Em.c B.geo _ 0).state from by simp, h]
  simp

lemma plain_cap_rect (hf : OFit .zoom A (rect s I c)) (hs : MeasurableSet s)
    (hi : MeasurableSet I) (δ : ℝ) :
    cap δ (O.plain A (rect s I c)) =
      ω.real s * volume.real I * (c + δ * c^2) := by
  rw [plain_cap O hf]
  simp only [rect_sq,integral_rect hs hi]
  ring

lemma plain_le_shade (hf : OFit .zoom A f) {q} (hq : Reg q) (hq' : ∀ a, 0 ≤ q a)
    (h : ∀ x, f x ≤ q x.1) :
    O.plain A f ≤ B.shade _ q := by
  apply ((O.laws.glass_plain A).shade hf hq (Eventually.of_forall hq') _).mp _ |>.2
  simp_rw [min_eq_left (h _)]
  exact le_rfl

lemma plain_rect [EmCore B.geo] [B.OK]
    (hs : MeasurableSet s) (hi : MeasurableSet I) (hn : Narrow A.width I)
    (hl : volume.real I = A.width) (hc : 0 ≤ c) :
    O.plain A (rect s I c) = B.screen _ s c := by
  have hf := fit_mask (mask_rect hs hi hn hc) hn
  have he : O.plain A (rect s I c) ≤ B.shade _ (patch s c) :=
    plain_le_shade O hf (reg_patch hs c) (indicator_nonneg fun _ _ => hc)
      (by intro x; by_cases h : x.1 ∈ s <;> by_cases g : x.2 ∈ I <;> simp [rect,patch,h,g,hc])
  by_contra h
  have hh := Ranked.rk_strictMono (he.lt_of_ne h)
  rw [Em.rk_eq,Em.rk_eq,plain_lon O hf,integral_rect hs hi,hl,A.width_zero,
    B.lon_shade _ (reg_patch hs c), patch, integral_indicator hs,setIntegral_const,smul_eq_mul,
    mul_comm (ω.real _),mul_assoc] at hh
  exact lt_irrefl _ hh

lemma plain_sup [EmCore B.geo]
    (hf : Mask f I) (hg : Mask g I) (hn : Narrow A.width I) :
    O.plain A (f ⊔ g) = O.plain A f ⊔ O.plain A g :=
  let h := (O.laws.glass_plain A).sup (fit_mask hf hn) (fit_mask hg hn)
    (fit_mask (hf.sup hg) hn)
  le_antisymm ((h _).mpr ⟨le_sup_left,le_sup_right⟩) (sup_le_iff.mpr ((h _).mp le_rfl))

end

namespace Bench

variable (w : Bench O J)

lemma narrow : Narrow w.A.width w.band := ⟨_,Subset.rfl⟩
lemma mask (hf : Scoped J s f) : Mask f w.band :=
  hf.mask.widen (Icc_subset_Icc_right (by gcongr; exact w.wide))

lemma fit (hf : Scoped J s f) : OFit .zoom w.A f :=
  fit_mask (w.mask hf) w.narrow

variable [O.OK]
lemma probe_zero : w.probe 0 = Em.c B.geo _ 0 :=
  (O.laws.glass_plain w.A).zero

lemma probe_pos (hf : Scoped J s f) : Em.c B.geo _ 0 ≤ w.probe f :=
  (O.laws.glass_plain w.A).nonneg (w.fit hf)

lemma probe_mono {t} (hf : Scoped J s f) (hg : Scoped J t g) (h : f ≤ g) :
    w.probe f ≤ w.probe g :=
  (O.laws.glass_plain w.A).mono (w.fit hf) (w.fit hg) (Eventually.of_forall h)

lemma cap_boxA (hc : 0 ≤ c) :
    cap J.δ (w.probe (J.boxA c)) = ω.real J.anchor * J.W * (c + J.δ * c^2) := by
  have h := w.fit (J.boxA_scoped hc)
  unfold Job.boxA at *
  rw [probe,plain_cap_rect O h J.anchor_sec.meas measurableSet_Ioo,J.band_length]

lemma cap_boxB (hc : 0 ≤ c) :
    cap J.δ (w.probe (J.boxB c)) = ω.real J.drive * J.W * (c + J.δ * c^2) := by
  have h := w.fit (J.boxB_scoped hc)
  unfold Job.boxB at *
  rw [probe,plain_cap_rect O h J.drive_sec.meas measurableSet_Ioo,J.band_length]

end Bench
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
