module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Covariance
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.ContactRules
import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Measure

/-! Incidence and strict margins under the contact integral. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open _root_.MeasureTheory Filter Topology

variable {G : Ground} {x y : G.Z} {χ : G.Pt}

theorem mem_incidence_iff {s : Set G.Z} :
    χ ∈ G.incidence x y s ↔ ∃ z ∈ s, z • (y • χ) = x • χ := by
  constructor
  · rintro ⟨d, hd, h⟩
    exact ⟨_, h, by simp [div_eq_mul_inv, mul_smul, hd]⟩
  · rintro ⟨z, h, hz⟩
    refine ⟨x⁻¹ * (z * y), by simp [mul_smul, hz], ?_⟩
    simpa

theorem mem_incidence_one {s : Set G.Z} :
    χ ∈ G.incidence 1 1 s ↔ ∃ z ∈ s, z • χ = χ := by simp [mem_incidence_iff]

theorem mem_incidence_of {s : Set G.Z} (h : x / y ∈ s) : χ ∈ G.incidence x y s :=
  ⟨1, one_smul _ _, by simpa⟩

theorem incidence_mono (x y : G.Z) : Monotone (G.incidence x y) := by
  rintro _ _ h _ ⟨d, hd, k⟩
  exact ⟨d, hd, h k⟩

theorem incidence_shift (b : Pattern G.Z) (x y) :
    G.incidence 1 1 (b.shift x y).carrier = G.incidence x y b.carrier := by
  simp [incidence]

variable [G.LambdaRules] {a b : Pattern G.Z}

theorem duration_out (h : χ ∉ G.incidence 1 1 a.carrier) : G.duration a χ = 0 := by
  rw [← duration_zero χ]
  apply lintegral_congr_ae
  filter_upwards [LambdaRules.fixes χ] with d hd
  have k : d ∉ a.carrier := fun hx => h (mem_incidence_one.mpr ⟨_, hx, hd⟩)
  simp [Pattern.of_notMem k]

theorem D_out (h : χ ∉ G.incidence x y a.carrier) : G.D a x y χ = 0 := by
  rw [D_eq]
  exact duration_out (by rwa [incidence_shift])

theorem duration_margin (h : a.Envelope b) (out : 1 ∉ a.carrier)
    (hx : χ ∈ G.incidence 1 1 a.carrier) :
    G.duration a χ < G.duration b χ := by
  by_contra! hn
  have e := ae_eq_of_ae_le_of_lintegral_le
    (Eventually.of_forall fun x => ENNReal.ofReal_le_ofReal (h.le.2 x))
    (duration_finite a out χ) b.measurable.ennreal_ofReal.aemeasurable hn
  obtain ⟨d, hd, fix⟩ := mem_incidence_one.mp hx
  apply LambdaRules.positive fix (show d ≠ 1 from fun h => out (h ▸ hd)) _ e
  obtain ⟨r, hr, hb⟩ := exists_between (h.margin d hd)
  filter_upwards [a.upper d r hr, h.cutoff.continuous.continuousAt.eventually
    (lt_mem_nhds hb)] with x ha hb
  exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (a.nonneg x) |>.mpr (ha.trans hb)).ne

theorem D_margin (h : a.Envelope b) (out : x / y ∉ a.carrier)
    (hx : χ ∈ G.incidence x y a.carrier) :
    G.D a x y χ < G.D b x y χ := by
  rw [D_eq, D_eq]
  exact duration_margin (h.shift x y) (by simpa) (by rwa [incidence_shift])

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
