module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Cellular
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Image
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Strobe
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Budget
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tariff

/-!
# Truncated strobe charge
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {f g : Frame L} {T : Finset (Mode L)}


lemma cost_nonneg (i) : 0 ≤ cost s.M i := shortCost_nonneg ..

lemma cost_finite (i) : Integrable (shortPower pulseStar) (s.M i) :=
  pulseStar_shortTest.power_integrable (s.image i).1.growth

def bill (T : Finset (Mode L)) (f g : Frame L) : ℝ :=
  ∑ i ∈ T, cost s.M i * (⟪i.facet f,i.facet g⟫_ℂ).re

lemma bill_comm (T) (f g) : s.bill T f g = s.bill T g f := by
  unfold bill
  exact Finset.sum_congr rfl fun _ _ => by rw [← inner_conj_symm]; rfl

lemma bill_add (T) (f g h) : s.bill T f (g+h) = s.bill T f g + s.bill T f h := by
  simp [bill,inner_add_right,mul_add,Finset.sum_add_distrib]

lemma bill_add_left (T) (f g h) : s.bill T (f+g) h = s.bill T f h + s.bill T g h := by
  rw [bill_comm,bill_add,bill_comm _ _ h,bill_comm _ _ h]

lemma bill_sq (T) (f) :
    s.bill T f f = ∑ i ∈ T, cost s.M i * ‖i.facet f‖^2 := by
  simp [bill, pow_two]

lemma bill_pos (T) (f) : 0 ≤ s.bill T f f := by
  rw [bill_sq]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (s.cost_nonneg i) (sq_nonneg _)

lemma bill_series (hf : Sunny f) :
    s.price (lamp f) = ∑' i, ENNReal.ofReal (cost s.M i * ‖i.facet f‖^2 / 2) := by
  rw [s.exact_price hf.lamp]
  change s.Q (chord strobe f) = _
  rw [Q_chord]
  refine tsum_congr fun i => ?_
  have e : s.tariff strobe i = ENNReal.ofReal (cost s.M i / 2) := by
    have eq : power strobe = shortPower pulseStar := rfl
    rw [tariff_eq _ (by rw [eq]; exact s.cost_finite i),eq,cost,shortCost]
    congr 1
    ring
  rw [e, ← ENNReal.ofReal_mul (div_nonneg (s.cost_nonneg i) zero_le_two),div_mul_eq_mul_div]

private lemma half (T) (f) :
    ((s.bill T f f / 2 : ℝ) : EReal) =
      ↑(∑ i ∈ T, ENNReal.ofReal (cost s.M i * ‖i.facet f‖^2 / 2)) := by
  rw [← max_eq_left (div_nonneg (s.bill_pos T f) zero_le_two), ← EReal.coe_ennreal_ofReal,
    bill_sq, Finset.sum_div, ENNReal.ofReal_sum_of_nonneg]
  exact fun i _ => div_nonneg (mul_nonneg (s.cost_nonneg i) (sq_nonneg _)) zero_le_two

lemma bill_le (hf : Sunny f) (T) :
    ((s.bill T f f / 2 : ℝ) : EReal) ≤ s.price (lamp f) := by
  rw [s.bill_series hf,half]
  exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (ENNReal.sum_le_tsum _)

lemma bill_eq (hf : Sunny f) (h : Band f T) :
    ((s.bill T f f / 2 : ℝ) : EReal) = s.price (lamp f) := by
  rw [s.bill_series hf,half,tsum_eq_sum (s := T)]
  intro i hi; simp [h.out hi]

def mist (T : Finset (Mode L)) (f g : Frame L) :=
  s.bill T f g - shortPole pulseStar * (⟪Mode.scalar.facet f, Mode.scalar.facet g⟫_ℂ).re

lemma mist_contacts {w} (hw : Sunny w) (hf : Sunny f) (hg : Sunny g)
    (hd : ∀ x, f x * g x = 0)
    (hb : Band (w+f) T) (hc : Band (w+g) T) : s.mist T f g ≤ 0 := by
  have m := s.mix hw.lamp hf.lamp hg.lamp (by
    intro z; rw [lamp_apply,lamp_apply,mul_mul_mul_comm,hd,mul_zero])
  simp only [← map_add] at m
  have h := (add_le_add (s.bill_le ((hw.add hf).add hg) T) (s.bill_le hw T)).trans m
  rw [← s.bill_eq (hw.add hf) hb,← s.bill_eq (hw.add hg) hc,s.cross_lamp] at h
  simp only [← EReal.coe_add,EReal.coe_le_coe_iff,bill_add,bill_add_left] at h
  unfold mist
  linarith [s.bill_comm T f g]

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
