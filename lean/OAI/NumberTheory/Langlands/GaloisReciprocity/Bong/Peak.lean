module

public import OAI.NumberTheory.Langlands.AverageParam
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bong.Hits
public import OAI.NumberTheory.Langlands.UnitaryCore

/-! # Moment at the peak of a compact character -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

open MeasureTheory.Langlands

open Filter

open _root_.MeasureTheory

private lemma moment {G : Type} [TopologicalSpace G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (g : G) (f : G → ℝ) (hf : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    {b : ℝ} (hb : 0 < b) (hg : b < f g) :
    ∃ n : ℕ, b^n < ∫ x, f x ^ n ∂μ := by
  obtain ⟨c,hc,hgc⟩ := exists_between hg
  let s := {x | c < f x}
  have hs : IsOpen s := isOpen_lt continuous_const hf
  have hμ : 0 < μ.real s := ENNReal.toReal_pos
    (hs.measure_pos μ ⟨g,hgc⟩).ne' (measure_ne_top μ s)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hμ ((div_lt_one (hb.trans hc)).mpr hc)
  rw [div_pow, div_lt_iff₀ <| pow_pos (hb.trans hc) n] at hn
  have hi : Integrable (fun x => f x ^ n) μ :=
    (hf.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨n, hn.trans_le ?_⟩
  calc
    _ = ∫ _x in s, c^n ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ x in s, f x ^ n ∂μ := setIntegral_mono_on
      (integrableOn_const) hi.integrableOn hs.measurableSet fun _ hx =>
        pow_le_pow_left₀ (hb.trans hc).le (le_of_lt hx) n
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall fun x => pow_nonneg (h0 x) _)


open PNT

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {I : Type} {S : Size I} {g : I → G}

/-- All character moments by Haar in prime mean. -/
def Moments (S : Size I) (g : I → G) : Prop :=
  ∀ Q : Param G, HasPNT S (fun i => Q.char (g i)) ((1 : Param G).homDim Q : ℂ)

private lemma real_mean [MeasurableSpace G] [BorelSpace G]
    (h : Moments S g) (Q : Param G) (f : G → ℝ) (hq : ∀ x, Q.char x = f x) :
    HasPNT S (fun i => f (g i)) (∫ x, f x ∂haarProb G) := by
  have hs : Q.char = fun x => (f x : ℂ) := funext hq
  have h0 := h Q
  rw [← Q.integral_char, hs] at h0
  simpa [integral_complex_ofReal] using h0.map Complex.reCLM


/-- Positive proportion near the identity character value. -/
lemma Moments.hits (h : Moments S g) (P : Param G) {η ε : ℝ} (hη : 0 < η)
    {Good : I → Prop} (hg : ∀ᶠ i in cofinite, P.dim - (P.char (g i)).re < η → Good i)
    (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop, ∃ T : Finset I,
      c * (Real.exp t / t) ≤ T.card ∧
      ∀ i ∈ T, S.L i ∈ Set.Ico t (t + ε) ∧ Good i := by
  borelize G
  let f := fun x => (P.char x).re * 2 + (2 * P.dim + 1)
  let Q := P + P.dual + (P.dim + P.dim + 1 : ℕ)
  have hQ (x) : Q.char x = f x := by
    apply Complex.ext <;> simp [Q, P.unitary_of_compact.char_inv, f]
    ring
  have fc : Continuous f := by unfold f; fun_prop (disch := exact P.continuous_char)
  have bd (x) : |(P.char x).re| ≤ P.dim :=
    (Complex.abs_re_le_norm _).trans (P.unitary_of_compact.norm_char_le _)
  have fpos (x) : 0 < f x := by dsimp [f]; linarith [(abs_le.mp (bd x)).1]
  obtain ⟨b, hb, hb1⟩ := exists_between
    (max_lt (fpos 1) (sub_lt_self (f 1) hη))
  obtain ⟨hb0,hb⟩ := max_lt_iff.mp hb
  obtain ⟨n,hn⟩ := moment (haarProb G) 1 f fc (fun x => (fpos x).le) hb0 hb1

  have cst : HasPNT S (fun _ => -(b^n)) (-(b^n)) := by
    simpa using (real_mean h 1 (fun _ => 1) (by simp)).smul (-(b^n))
  have hq := real_mean h (Q^n) (fun x => f x ^ n) (by simp [hQ])
  have f1 : f 1 = (P.dim : ℝ) * 2 + (2 * P.dim + 1) := by simp [f]
  refine Bong.hits (hq.add cst) (sub_pos.mpr hn) (pow_pos (fpos 1) n) ?_ hε
  filter_upwards [hg] with i hi
  rw [← sub_eq_add_neg, sub_pos]
  intro hp
  constructor
  · apply hi
    have hl : b < f (g i) := by
      by_contra! hx
      exact hp.not_ge <| pow_le_pow_left₀ (fpos _).le hx n
    unfold f at hl
    linarith
  · refine (sub_le_self _ (pow_nonneg hb0.le n)).trans ?_
    apply pow_le_pow_left₀ (fpos _).le
    rw [f1]
    unfold f
    linarith [(abs_le.mp (bd (g i))).2]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Bong

