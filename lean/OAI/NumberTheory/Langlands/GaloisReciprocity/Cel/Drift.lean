module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Film

/-!
# Averaging pair laws
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands MeasureTheory.Langlands

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace

variable {L : Lab}


abbrev Pair (L : Lab) := Measure (L.G × L.G)

structure Coupled (μ : Pair L) : Prop where
  left : μ.map Prod.fst = haarProb L.G
  right : μ.map Prod.snd = haarProb L.G

lemma Coupled.prob {μ : Pair L} (h : Coupled μ) : IsProbabilityMeasure μ :=
  ⟨by simpa [Measure.map_apply measurable_fst] using congrArg (· univ) h.left⟩

abbrev Hands (L : Lab) := L.A × L.A

def palms (L : Lab) : Measure (Hands L) := (haarProb L.A).prod (haarProb L.A)
instance : IsProbabilityMeasure (palms L) := by unfold palms; infer_instance

def slide (k : Hands L) (x : L.G) : L.G := (k.2 : L.G) * x * (k.1 : L.G)⁻¹

def both (k : Hands L) (p : L.G × L.G) := (slide k p.1, slide k p.2)

def drift (μ : Pair L) : Pair L :=
  (μ.prod (palms L)).map fun z => both z.2 z.1

@[fun_prop]
lemma continuous_slide {T : Type*} [TopologicalSpace T]
    {k : T → Hands L} {x : T → L.G} (hk : Continuous k) (hx : Continuous x) :
    Continuous (fun t => slide (k t) (x t)) := by unfold slide; fun_prop

@[fun_prop]
lemma continuous_both {T : Type*} [TopologicalSpace T]
    {k : T → Hands L} {x : T → L.G × L.G} (hk : Continuous k) (hx : Continuous x) :
    Continuous (fun t => both (k t) (x t)) := by unfold both; fun_prop

lemma slide_mp (k : Hands L) : MeasurePreserving (slide k) (haarProb L.G) (haarProb L.G) :=
  (measurePreserving_mul_right _ _).comp (measurePreserving_mul_left _ _)

lemma Coupled.drifted {μ : Pair L} (h : Coupled μ) : Coupled (drift μ) := by
  have := h.prob
  have H (g) (hg : Measurable g) (hm : μ.map g = haarProb L.G)
      (he : ∀ k p, g (both k p) = slide k (g p)) :
      (drift μ).map g = haarProb L.G := by
    have hp : MeasurePreserving g μ (haarProb L.G) := ⟨hg,hm⟩
    ext s hs
    rw [drift, Measure.map_map hg (by fun_prop), Measure.map_apply (by fun_prop) hs,
      Measure.prod_apply_symm (by exact (by fun_prop : Measurable _) hs)]
    simp only [preimage_preimage, comp_apply, he]
    simp_rw [show ∀ k, μ ((fun p => slide k (g p)) ⁻¹' s) = _ from
      fun k => ((slide_mp k).comp hp).measure_preimage hs.nullMeasurableSet]
    simp
  exact ⟨H _ measurable_fst h.left (fun _ _ => rfl),
    H _ measurable_snd h.right (fun _ _ => rfl)⟩

lemma Coupled.swap {μ : Pair L} (h : Coupled μ) : Coupled (μ.map Prod.swap) :=
  ⟨(Measure.map_map measurable_fst measurable_swap).trans h.right,
    (Measure.map_map measurable_snd measurable_swap).trans h.left⟩

lemma drift_swap (μ : Pair L) [IsFiniteMeasure μ] :
    drift (μ.map Prod.swap) = (drift μ).map Prod.swap := by
  unfold drift
  nth_rw 1 [← Measure.map_id (μ := palms L)]
  rw [Measure.map_prod_map _ _ measurable_swap measurable_id,
    Measure.map_map, Measure.map_map] <;> try fun_prop
  rfl

lemma pull {X Y : Type*} [TopologicalSpace X] [MeasurableSpace X] [CompactSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] {f : Y → ℂ}
    (h : IsSignal f) {g : X → Y} (hg : Measurable g) :
    IsSignal (fun x => f (g x)) := h.comp hg (HasCompactSupport.of_compactSpace _)

lemma Frame.both_signal (f g : Frame L) :
    IsSignal (fun p : L.G × L.G => conj (f p.1) * g p.2) :=
  (pull (star f).signal measurable_fst).mul (pull g.signal measurable_snd)

lemma drift_integral (μ : Pair L) [IsFiniteMeasure μ] {f : L.G × L.G → ℂ}
    (hf : IsSignal f) :
    (∫ p, f p ∂drift μ) = ∫ p, ∫ k, f (both k p) ∂palms L ∂μ := by
  rw [drift, integral_map (by fun_prop) hf.measurable.aestronglyMeasurable, integral_prod]
  exact (pull hf (by fun_prop)).integrable

lemma slide_coe (k : Hands L) (a : L.A) :
    slide k a = (↑(k.2 * a * k.1⁻¹) : L.G) := rfl

lemma slide_blank (k : Hands L) {x : L.G} (hx : x ∉ L.A) : slide k x ∉ L.A := by
  intro h
  apply hx
  simpa [slide] using mul_mem (inv_mem k.2.property) (mul_mem h k.1.property)

lemma Frame.slide_blank_eq (f : Frame L) (k : Hands L) {x : L.G} (hx : x ∉ L.A) :
    f (slide k x) = f x := by
  exact f.same ((Lab.raw_of_notMem (slide_blank k hx)).trans (Lab.raw_of_notMem hx).symm)

lemma slide_raw (k : Hands L) {x y} (e : L.raw x = L.raw y) :
    L.raw (slide k x) = L.raw (slide k y) := by
  induction x using Lab.byAdmission with
  | yes a =>
    induction y using Lab.byAdmission with
    | yes b =>
      simp only [slide_coe, Lab.raw_coe, Sum.inl.injEq, map_mul] at *
      rw [e]
    | no y hy => simp [Lab.raw_of_notMem hy] at e
  | no x hx =>
    induction y using Lab.byAdmission with
    | yes b => simp [Lab.raw_of_notMem hx] at e
    | no y hy =>
      rw [Lab.raw_of_notMem (slide_blank k hx), Lab.raw_of_notMem (slide_blank k hy)]

lemma slide_raw_right (b : L.A) {x y} (e : L.raw x = L.raw y) :
    L.raw (x * b) = L.raw (y * b) := by simpa [slide] using slide_raw (b⁻¹,1) e

lemma slide_blank_frame (k : Hands L) (x : L.G) :
    Frame.blank L (slide k x) = Frame.blank L x := by
  induction x using Lab.byAdmission with
  | no x hx => exact Frame.slide_blank_eq _ k hx
  | yes a => simp only [slide_coe, Frame.coe_blank, Lab.contrast, Lab.extend_coe]

lemma hands_fix (f : Frame L) (a : L.A) :
    (∫ k, f (slide k a) ∂palms L) = ∫ l : L.A, f l ∂haarProb L.A := by
  rw [palms, integral_prod _ (pull f.signal (by fun_prop)).integrable]
  simp_rw [slide_coe, mul_assoc, integral_mul_right_eq_self (fun l : L.A => f l)]
  simp

lemma left_average (f : Frame L) (x : L.G) :
    (∫ l : L.A, f ((l:L.G)⁻¹ * x) ∂haarProb L.A) =
      (port (Film.white L) * f) x := by
  rw [Frame.coe_mul, fuse, mulConv_apply, port_coe, Lab.port_integral_mul
    (g := fun y => f (y⁻¹ * x))]
  simp

lemma hands_average (f : Frame L) (x : L.G) :
    (∫ k, f (slide k x) ∂palms L) = mean f + (Frame.blank L * f) x := by
  rw [Frame.blank, sub_mul, Frame.white_mul]
  simp only [coe_sub, Pi.sub_apply, coe_smul, Frame.coe_white,
    Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, add_sub_cancel]
  rw [← left_average]
  induction x using Lab.byAdmission with
  | yes a =>
    rw [hands_fix]
    change _ = ∫ l : L.A, f ↑(l⁻¹ * a) ∂haarProb L.A
    rw [integral_inv_eq_self (fun l : L.A => f ↑(l * a)),
      integral_mul_right_eq_self (fun l : L.A => f l)]
  | no x hx =>
    have e (l : L.A) : f ((l:L.G)⁻¹ * x) = f x :=
      f.same (by rw [Lab.raw_of_notMem (Lab.inv_mul_blank l hx), Lab.raw_of_notMem hx])
    simp [Frame.slide_blank_eq _ _ hx,e]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
