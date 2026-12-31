module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wild.Deep
import OAI.NumberTheory.Langlands.UpperRam.WildMeasure

/-!
# Remainder on a band of depths
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace FundamentalCurve.Wild

open MeasureTheory.Langlands

open WeilDegree UpperRam _root_.MeasureTheory Set Topology Function
open scoped ENNReal Pointwise

variable {V : Type} [Group V] [TopologicalSpace V] [WeilDegree V]
  [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V] [UpperRam V]

variable {a b c : ℝ}

variable (V) in
/-- Depth in [a,b), intersected with positive-depth. -/
def band (a b : ℝ) : Set V := (deep V : Set V) ∩
  ((ram (W := V) a : Set V) \ (ram (W := V) b : Set V))

omit [T2Space V] [SecondCountableTopology V] [LocallyCompactSpace V] in
lemma measurableSet_band : MeasurableSet (band V a b) :=
  measurableSet_deep.inter ((UpperRam.closed _).measurableSet.diff
    (UpperRam.closed _).measurableSet)

section
omit [MeasurableSpace V] [BorelSpace V] [T2Space V] [SecondCountableTopology V]
  [LocallyCompactSpace V]

lemma one_notMem_band : 1 ∉ band V a b := fun h => h.2.2 ((ram _).one_mem)

lemma band_mul {x y : V} (hx : x ∈ band V a b) (hy : y ∈ deep V)
    (hy' : y ∈ ram b) (hab : a ≤ b) :
    x * y ∈ band V a b := by
  exact ⟨(deep _).mul_mem hx.1 hy,
    (ram _).mul_mem hx.2.1 (UpperRam.antitone hab hy'),
    fun h => hx.2.2 (((ram _).mul_mem_cancel_right hy').mp h)⟩

lemma band_add (hab : a ≤ b) (hbc : b ≤ c) :
    band V a c = band V a b ∪ band V b c ∧ Disjoint (band V a b) (band V b c) := by
  refine ⟨?_,disjoint_left.mpr fun _ h h' => h.2.2 h'.2.1⟩
  ext x
  constructor
  · rintro ⟨h,h1,h2⟩
    by_cases e : x ∈ ram b
    · exact Or.inr ⟨h,e,h2⟩
    exact Or.inl ⟨h,h1,e⟩
  · rintro (⟨h,h1,h2⟩ | ⟨h,h1,h2⟩)
    · exact ⟨h,h1,fun h' => h2 (UpperRam.antitone hbc h')⟩
    · exact ⟨h,UpperRam.antitone hab h1,h2⟩

lemma band_conj (x y : V) :
    x * y * x⁻¹ ∈ band V a b ↔ y ∈ band V a b := by
  have h (S : Subgroup V) [n : S.Normal] : x * y * x⁻¹ ∈ S ↔ y ∈ S :=
    ⟨fun h => by simpa [mul_assoc] using n.conj_mem _ h x⁻¹, fun h => n.conj_mem _ h x⟩
  simp [band,h]

end

omit [SecondCountableTopology V] [LocallyCompactSpace V] in
lemma Rich.ae_band (h : Rich V) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ x ∂subHaar (ram r), (x ∈ band V a b ↔ r ∈ Ico a b) := by
  have e (t : ℝ) : ∀ᵐ x ∂subHaar (ram r), (x : V) ∈ ram t ↔ t ≤ r := by
    by_cases p : t ≤ r
    · exact (ae_subHaar _).mono fun _ hx => iff_of_true (UpperRam.antitone p hx) p
    have q : ∀ᵐ x ∂subHaar (ram r), (x : V) ∉ ram t := by
      simpa [ae_iff] using h.thin _ _ hr.le (lt_of_not_ge p)
    exact q.mono fun _ hx => iff_of_false hx p
  filter_upwards [ae_subHaar _, e a, e b] with x hx h1 h2
  have : x ∈ deep V := ⟨_,hr,hx⟩
  simp [band,this,h1,h2]

lemma Rich.band_measure (h : Rich V) (ha : 0 ≤ a) {S : Set V} (hS : MeasurableSet S) :
    wildMeasure V (band V a b ∩ S) =
      ∫⁻ r in Ico a b, subHaar (ram r) S := by
  rw [wildMeasure_apply _ (measurableSet_band.inter hS)]
  calc
    _ = ∫⁻ r in Ioi 0, (Ico a b).indicator (fun r => subHaar (ram r) S) r := by
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
      by_cases hr' : r ∈ Ico a b
      · rw [indicator_of_mem hr']
        apply measure_congr
        filter_upwards [h.ae_band (a := a) (b := b) hr] with x hx
        change (x ∈ band V a b ∧ x ∈ S) = (x ∈ S)
        simp [hx,hr']
      · rw [indicator_of_notMem hr', ← measure_empty (μ := subHaar (ram (W := V) r))]
        apply measure_congr
        filter_upwards [h.ae_band (a := a) (b := b) hr] with x hx
        change (x ∈ band V a b ∧ x ∈ S) = False
        simp [hx,hr']
    _ = _ := by
      rw [setLIntegral_congr Ioi_ae_eq_Ici, lintegral_indicator measurableSet_Ico,
        Measure.restrict_restrict measurableSet_Ico, inter_eq_left.mpr
          (show Ico a b ⊆ Ici 0 from fun _ hx => ha.trans hx.1)]


variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
  [MeasurableSpace W] [BorelSpace W] [T2Space W] [SecondCountableTopology W]
  [LocallyCompactSpace W]

/-- Bundling for convenience in this proof. -/
structure Problem (W V : Type)
    [Group W] [TopologicalSpace W] [WeilDegree W] [MeasurableSpace W] [BorelSpace W]
    [T2Space W] [SecondCountableTopology W] [LocallyCompactSpace W]
    [Group V] [TopologicalSpace V] [WeilDegree V] [MeasurableSpace V] [BorelSpace V]
    [T2Space V] [SecondCountableTopology V] [LocallyCompactSpace V] [UpperRam V] where
  π : W →ₜ* V
  σ : Measure W
  law : Law π σ
  rich : Rich V

namespace Problem

variable (p : Problem W V)

def stripe (a b : ℝ) : Measure W := p.σ.restrict (p.π ⁻¹' band V a b)

lemma mband : MeasurableSet (p.π ⁻¹' band V a b) :=
  (map_continuous p.π).measurable measurableSet_band

lemma stripe_le (a b : ℝ) : p.stripe a b ≤ p.σ := Measure.restrict_le_self

lemma ae_stripe (a b : ℝ) : ∀ᵐ x ∂p.stripe a b, p.π x ∈ band V a b :=
  ae_restrict_mem p.mband

lemma stripe_add (hab : a ≤ b) (hbc : b ≤ c) :
    p.stripe a c = p.stripe a b + p.stripe b c := by
  obtain ⟨h,h'⟩ := band_add (V := V) hab hbc
  rw [stripe,h,preimage_union,Measure.restrict_union (h'.preimage _) p.mband]
  rfl

lemma stripe_conj (a b : ℝ) (x : W) :
    (p.stripe a b).map (fun y => x * y * x⁻¹) = p.stripe a b := by
  unfold stripe
  conv_rhs =>
    rw [← p.law.map_conj_eq x, Measure.restrict_map (by fun_prop) p.mband]
  congr 2
  ext y
  simp [band_conj]

lemma stripe_preimage (ha : 0 ≤ a) (b : ℝ) {S : Set V} (hS : MeasurableSet S) :
    p.stripe a b (p.π ⁻¹' S) = ∫⁻ r in Ico a b, subHaar (ram r) S := by
  rw [stripe, Measure.restrict_apply ((map_continuous p.π).measurable hS), inter_comm,
    ← preimage_inter, p.law.proj _ (measurableSet_band.inter hS)
      (fun h => one_notMem_band h.1), p.rich.band_measure ha hS]

lemma stripe_mass (ha : 0 ≤ a) (b : ℝ) :
    p.stripe a b univ = ENNReal.ofReal (b-a) := by
  have := fun r => prob_subHaar (compact_ram V r)
  simpa using p.stripe_preimage ha b MeasurableSet.univ

lemma stripe_finite (ha : 0 ≤ a) (b : ℝ) : IsFiniteMeasure (p.stripe a b) :=
  ⟨by rw [p.stripe_mass ha]; exact ENNReal.ofReal_lt_top⟩

lemma stripe_bound (ha : 0 ≤ a) (b : ℝ) (S : Set W) :
    p.stripe a b S ≤ ENNReal.ofReal (b-a) :=
  (measure_mono (subset_univ S)).trans (p.stripe_mass ha b).le

/-- Left-limit argument for distribution functions. -/
lemma stripe_lim (ha : 0 ≤ a) (hab : a < b) (S : Set W) :
    p.stripe a b S = ⨆ c ∈ Ico a b, p.stripe a c S := by
  have e {c} (hc : c ∈ Ico a b) :
      p.stripe a b S = p.stripe a c S + p.stripe c b S := by
    rw [p.stripe_add hc.1 hc.2.le]
    rfl
  refine le_antisymm ?_ (iSup₂_le fun c hc => by rw [e hc]; exact le_self_add)
  apply ENNReal.le_of_forall_pos_le_add
  intro ε hε _
  have hp : 0 < (ε : ℝ) := hε
  let c := max a (b - ε)
  have hc : c ∈ Ico a b := ⟨le_max_left .., max_lt hab (sub_lt_self _ hp)⟩
  rw [e hc]
  have : b - c ≤ ε := sub_le_comm.mp (le_max_right ..)
  apply add_le_add
  · exact le_iSup₂_of_le c hc le_rfl
  · exact (p.stripe_bound (ha.trans hc.1) _ _).trans
      (by simpa using ENNReal.ofReal_le_ofReal this)

end Problem

end OAI.NumberTheory.Langlands.FundamentalCurve.Wild
