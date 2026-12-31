module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Measure
public import OAI.Analysis.Langlands.Energy.MeshBudget
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel

/-! Energy of pixel labels and masks on a ribbon. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open Angular Tiles Analysis.Langlands.Energy TimeGroup Set Real

variable {K : Sky} {α : Type*}

namespace Leaf

/-- Restrict shape by a measurable set. -/
def veil (X : Shape K) {A : Set K.Z} (hA : MeasurableSet A) : Shape K :=
  ⟨X.side, X.thick.restrict hA⟩

@[simp] theorem thick_veil (X : Shape K) {A : Set K.Z} (hA : MeasurableSet A) (z) :
    (veil X hA).thick z = A.indicator X.thick z := rfl

theorem veil_mask (X : Shape K) {A : Set K.Z} (hA : MeasurableSet A) :
    (veil X hA).Mask X :=
  .of_forall fun z ↦ by
    rw [thick_veil, indicator]
    split <;> simp

@[simp] theorem veil_univ (X : Shape K) : veil X MeasurableSet.univ = X := by
  cases X
  unfold veil
  congr
  ext
  simp

/-- Pixel partition by tag. -/
@[instance_reducible] def pixel (X : Shape K) {ι : Type} [Fintype ι] [Nonempty ι]
    {tag : K.Z → ι} (hm : ∀ i, MeasurableSet {z | tag z = i}) : Pixel X where
  pane := ι
  shape i := veil X (hm i)
  partition := {
    side := fun _ ↦ rfl
    mask := fun _ ↦ veil_mask ..
    ae := .of_forall fun z ↦ by
      rw [Fintype.sum_eq_single (tag z)]
      · simp
      · intro i h; simp [h.symm] }

/-- Carrier membership is determined by the label. -/
def Reads (label : K.Z → α) (r : Ribbon K) : Prop :=
  ∀ z w, label z = label w → (z.2 ∈ r.carrier ↔ w.2 ∈ r.carrier)

variable (r : Ribbon K) (s : Side)

/-- Peak thickness. -/
def amp (b : Band) : ℝ :=
  b.basis s * (r.D.factor * b.m / b.w)

/-- Tariff cost for pixel masks. -/
def tariff (b : Band) (L C : ℝ) : ℝ :=
  r.D.factor ^ 2 * C * ((L - log b.w) * b.w⁻¹) * b.vol s

variable {b : Band}

theorem amp_pos (hb : b.Good) : 0 < amp r s b :=
  mul_pos (b.basis_pos _) (div_pos (mul_pos r.D.pos hb.mp) hb.wp)

theorem amp_eq (hb : b.Good) :
    exp b.t * amp r s b ^ 2 * b.w = r.D.factor ^ 2 * b.vol s / b.w := by
  have hw := hb.wp
  rw [b.vol_eq, amp]
  field_simp

theorem tariff_eq (hb : b.Good) (L C : ℝ) :
    tariff r s b L C =
      C * (L + -log b.w) * exp b.t * amp r s b ^ 2 * b.w := by
  rw [mul_assoc (C * _), mul_assoc (C * _), amp_eq _ _ hb]
  unfold tariff; ring

theorem slot_in (hb : b.Good) :
    InBand b.t b.w (amp r s b) (r.slot s b).thick := by
  refine ⟨fun z ↦ ?_, fun z hz ↦ Ioc_subset_Icc_self (r.mem_support hz).1⟩
  by_cases h : (r.slot s b).thick z = 0
  · exact h.trans_le (amp_pos _ _ hb).le
  have hz := r.mem_support h
  rw [r.thick_of_mem hb s hz, amp, Band.basis]
  apply mul_le_mul_of_nonneg_right _ (div_pos (mul_pos r.D.pos hb.mp) hb.wp).le
  rw [exp_le_exp]
  exact mul_le_mul_of_nonpos_left hz.1.1.le (by cases s <;> simp [Band.coeff])

variable {label : K.Z → α}

theorem slot_piece (hb : b.Good) (hr : Reads label r) :
    Piece label ∅ b.t b.w (amp r s b) (r.slot s b).thick := by
  refine ⟨slot_in _ _ hb, ?_⟩
  intro z w e hiz hle hiw _
  by_cases hc : z.2 ∈ r.carrier
  · rw [r.thick_of_mem hb s ⟨⟨hiz, hle.trans hiw.le⟩, hc⟩,
      r.thick_of_mem hb s ⟨⟨hiz.trans_le hle, hiw.le⟩, (hr z w e).mp hc⟩]
    cases s
    · left; simp [Band.coeff]
    · right
      simp only [Band.coeff, neg_one_mul, exp_neg]
      field_simp
  · left
    have hz : (r.slot s b).thick z = 0 := by_contra fun h ↦ hc (r.mem_support h).2
    symm; refine Eq.trans ?_ hz.symm
    by_contra h; exact hc ((hr z w e).mpr (r.mem_support h).2)

theorem veil_piece {X : Shape K} {t : Finset ℝ} {x w a : ℝ}
    (hx : Piece label t x w a X.thick)
    {A : Set K.Z} (hm : MeasurableSet A)
    (h : ∀ z v, label z = label v → (z ∈ A ↔ v ∈ A)) :
    Piece label t x w a (veil X hm).thick := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro z
    rw [thick_veil]
    apply le_trans _ (hx.band.1 z)
    rw [indicator]
    split
    · exact le_rfl
    · exact X.thick.nonneg z
  · intro z
    rw [thick_veil, indicator]
    split
    · exact hx.band.2 z
    · simp
  · intro z v e hz hle hv hc
    rw [thick_veil, thick_veil]
    by_cases h₁ : z ∈ A
    · rw [indicator_of_mem h₁, indicator_of_mem ((h z v e).mp h₁)]
      exact hx.step z v e hz hle hv hc
    · left
      rw [indicator_of_notMem h₁, indicator_of_notMem ((h z v e).not.mp h₁)]

variable {L C : ℝ}

theorem slot_pay (hb : b.Good) (hr : Reads label r)
    (h : MeshBudget K.energy label L C) :
    (r.slot s b).Regular ∧ (r.slot s b).energy ≤ tariff r s b L C := by
  have hw := hb.ws.trans (show (1/10:ℝ) ≤ 1 by norm_num)
  have hp := slot_piece r s hb hr
  refine ⟨⟨h.jordan hp hw, h.finite hp hw⟩, ?_⟩
  rw [tariff_eq _ _ hb]
  exact h.pay_one (amp_pos r s hb).le hp hw hb.log_bound
    (by simp; positivity) (by rw [neg_neg, exp_log hb.wp])

theorem pixel_pay (hb : b.Good) (hr : Reads label r)
    (h : MeshBudget K.energy label L C)
    {ι : Type} [Fintype ι] [Nonempty ι] {tag : K.Z → ι}
    (hm : ∀ i, MeasurableSet {z | tag z = i})
    (he : ∀ z w, label z = label w → tag z = tag w) :
    let px := pixel (r.slot s b) hm
    (∀ i, (px.shape i).Regular) ∧ ∑ i, (px.shape i).energy ≤ tariff r s b L C := by
  intro px
  have hw := hb.ws.trans (show (1/10:ℝ) ≤ 1 by norm_num)
  have hp i : Piece label ∅ b.t b.w (amp r s b) (px.shape i).thick :=
    veil_piece (slot_piece r s hb hr) _ (fun z w e ↦ by simp [he z w e])
  refine ⟨fun i ↦ ⟨h.jordan (hp i) hw, h.finite (hp i) hw⟩, ?_⟩
  rw [tariff_eq _ _ hb]
  apply h.pay (amp_pos r s hb).le hp _ hw hb.log_bound
    (by simp; positivity) (by rw [neg_neg, exp_log hb.wp])
  intro i j e z
  simp only [px, pixel, thick_veil, indicator, mem_ofPred]
  split
  · rename_i hi
    have hj : tag z ≠ j := fun h ↦ e (hi.symm.trans h)
    simp [hj]
  · simp

end Leaf
end OAI.NumberTheory.Langlands.GaloisReciprocity
