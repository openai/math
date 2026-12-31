module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Winding.Shelf

/-!
# A pointwise price bound (single prime compensation)

The Φ estimate used in Paper 7. Keep the exact leading coefficient
and second moment. Common law but no shared grid or orientation
hypothesis across labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Winding

open _root_.MeasureTheory Real _root_.NumberField ArithmeticIntersections Price

variable {K : GField} {p : Nat.Primes}
    {R : Arith} [R.Coherent] {v : R.Place} {s : Arith.Specialization v}
    {X Y : R.Bundle} {r w b : ℝ}
    {I : FBand b} {c : K.G → ℝ}

lemma bot_card : Nat.card (⊥ : GField).G = 1 :=
  (GField.card_G _).trans LField.d_bot

lemma coset_univ (K : GField) : Coset ⊥ K Set.univ := by
  have : Subsingleton (⊥ : GField).G := Fintype.card_le_one_iff_subsingleton.mp
    (by simpa only [← Nat.card_eq_fintype_card] using bot_card.le)
  exact ⟨bot_le,1,Set.ext fun _ => ⟨fun _ => Subsingleton.elim ..,fun _ => trivial⟩⟩

lemma coat_const_mass (K : GField) (I : FBand b) {a : ℝ} (ha : 0 ≤ a) :
    (coat I (fun _ : K.G => a)).mass = I.len * a := by
  simpa only [cap, Set.indicator_univ, bot_card, Nat.cast_one, div_one] using (coset_univ K).mass I ha

lemma grid_prob (hy : Y.rank = 1) {Ω : Type} [Preorder Ω] [MeasurableSpace Ω]
    (D : Grid Ω Y.Cut) : IsProbabilityMeasure D.law := by
  have h := Arith.Bundle.grid_mass D
  rw [hy] at h
  rw [measureReal_def] at h
  apply isProbabilityMeasure_iff.mpr
  rw [← ENNReal.ofReal_toReal (measure_ne_top D.law _), h, ENNReal.ofReal_one]

private lemma linear_rescale (w m K D z t : ℝ) {a : ℝ} (ha : 0 < a) :
    w * (m * a) * (z / a) + (K + D * a^2) * (t / a^2) =
    w * m * z + (K / a^2 + D) * t := by
  field_simp

variable [KernelDiffAPI] [R.Excess] [s.Good]

variable {P : (K : GField) → Profile K.G → X.Cut}
    (h : Shelf p s X w P)

include h

theorem Shelf.phi (hy : Y.Neutral) (hy' : Y.rank = 1)
    (hI : I.len ≤ log 2)
    {a : ℝ} (ha : 0 < a) (hw : I.len * a < w)
    {d : ℝ} (hm : Margin ⊥ K p d)
    {A : K.G → Score Y.Cut} (hA : Dial Y (fun _ => a) A)
    {μ : Measure ℝ} (hμ : ∀ i, (A i).law = μ) :
    let y := scorePieces X Y (P K) I A
    (X.tensor Y).Rational (⨆ i, y i) ∧
    (X.tensor Y).debit (⨆ i, y i) + s.loss (X.tensor Y) y ≤
      w * I.moment * (∫ x, x ∂μ) +
      (scalarLoss s X (P K) I (fun _ => a) / a^2 +
        (300 + 3*d) * I.lower * I.len * log (2/I.len)) * (∫ x, x^2 ∂μ) := by
  have mass : (coat I (fun _ : K.G => a)).mass < w := by
    rwa [coat_const_mass K I ha.le]
  obtain ⟨_,hf⟩ := h.costFrame hy (hy'.symm ▸ one_pos) (fun _ => ha.le) mass
  have law i : (A i).grid.law = μ := hμ i
  have : IsProbabilityMeasure μ := (law 1) ▸ grid_prob hy' _
  have ht : ∀ᵐ x ∂μ, x / a ∈ Set.Icc 0 1 := by
    rw [← law 1]
    filter_upwards [((A 1).realizes.inRange_iff ..).mp (hA.range 1)] with x hx
    exact ⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx.2⟩
  have hr := hf.mix hy' hA ht (by fun_prop) (fun i => ⟨_, (hA.clear i).grid hy, law i, by
    simpa only [div_mul_cancel₀ _ ha.ne'] using (A i).realizes⟩)
  have hC := coset_univ K
  have hw' : (coat I (cap (Set.univ : Set K.G) a)).mass < w := by
    simpa [cap] using mass
  have hb := h.budget hI hC ha.le hw' hm
  rw [hC.moment I ha.le, bot_card, Nat.cast_one, div_one, cap, Set.indicator_univ] at hb
  have he := hr.linear hb
  simp only [div_pow,integral_div] at he
  rw [show (300 + 3*d) * I.lower * a^2 * I.len * log (2/I.len) =
      (300 + 3*d) * I.lower * I.len * log (2/I.len) * a^2 by ring,
    linear_rescale _ _ _ _ _ _ ha, rotor, Arith.Specialization.burden,
    h.weight, one_mul] at he
  exact ⟨hf.rational_join hy hA,he⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Winding
