module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Bill
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Heavy

/-!
# Bill rate and its lower bound
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


namespace Corona

variable (s : Corona L) {f g : Frame L} {T : Finset (Mode L)}


def rate (i) := shortCoeff (s.M i) i.offset pulseStar

lemma star_cost : s.rate .scalar = costStar := by
  rw [rate,s.scalar.measure_absolute s.sparse]
  rfl

lemma rate_formula (i) :
    s.rate i = cost s.M i - (if i = Mode.scalar then shortPole pulseStar else 0) := by
  rw [rate,shortCoeff_eq,cost]; cases i <;> simp [Mode.offset]

lemma rate_twin (i) : s.rate i.twin = s.rate i := by
  rw [rate_formula,rate_formula,cost,cost,shortCost,shortCost,← s.twin_measure,
    integral_map measurable_neg.aemeasurable (shortPower_continuous _).aestronglyMeasurable]
  simp [shortPower_neg]

lemma rate_nn {i} (h : i ≠ Mode.scalar) : 0 ≤ s.rate i := by
  rw [rate_formula,ite_eq_right h,sub_zero]
  exact s.cost_nonneg i

lemma rate_den {a} (h : |costStar| < a) (i) : 0 < a + s.rate i := by
  by_cases e : i = Mode.scalar
  · rw [e,s.star_cost]; linarith [neg_le_abs costStar]
  · exact add_pos_of_pos_of_nonneg ((abs_nonneg _).trans_lt h) (s.rate_nn e)

lemma mist_sum (ht : Mode.scalar ∈ T) (f g) :
    s.mist T f g = ∑ i ∈ T, s.rate i * (⟪i.facet f, i.facet g⟫_ℂ).re := by
  simp [rate_formula,sub_mul,ite_mul,mist,bill,Finset.sum_sub_distrib,ht]

def pressure (a : ℝ) (T : Finset (Mode L)) (f g : Frame L) :=
  a * (⟪f,g⟫_ℂ).re + s.mist T f g

lemma pressure_add_left (a T f g h) :
    s.pressure a T (f+g) h = s.pressure a T f h + s.pressure a T g h := by
  simp only [pressure,mist,bill_add_left,map_add,inner_add_left,Complex.add_re]
  ring

lemma pressure_pos {a} (ha : |costStar| < a) (ht : Mode.scalar ∈ T)
    (hf : Continuous f) (hne : f ≠ 0) : 0 < s.pressure a T f f := by
  have sqf : 0 < ‖f‖^2 := pow_pos (Frame.norm_pos_imp f hf hne) _
  rw [pressure,s.mist_sum ht]
  simp only [inner_self_eq_norm_sq_to_K]
  change 0 < a * ((↑‖f‖ : ℂ)^2).re +
    ∑ i ∈ T, s.rate i * ((↑‖i.facet f‖ : ℂ)^2).re
  simp only [← Complex.ofReal_pow,Complex.ofReal_re]
  rw [← Finset.add_sum_erase _ _ ht,← add_assoc,s.star_cost]
  refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg (fun i h =>
    mul_nonneg (s.rate_nn (Finset.mem_erase.mp h).1) (sq_nonneg _)))
  have b : - |costStar| * ‖f‖^2 ≤ costStar * ‖Mode.scalar.facet f‖^2 := by
    calc
      _ ≤ - |costStar| * ‖Mode.scalar.facet f‖^2 := by
        apply mul_le_mul_of_nonpos_left _ (by simp)
        gcongr; exact Mode.scalar.norm_facet _
      _ ≤ _ := by gcongr; exact neg_abs_le _
  nlinarith

lemma band_inner (hf : Band f T) (g : Frame L) :
    (⟪f,g⟫_ℂ).re = ∑ i ∈ T, (⟪i.facet f,i.facet g⟫_ℂ).re := by
  conv_lhs => rw [← hf.eq, sum_inner, Complex.re_sum]
  simp only [Mode.adjoint,Mode.idem]

lemma pressure_solve {a} (ht : Mode.scalar ∈ T) (hf : Band f T) (hg : Band g T)
    (he : ∀ i, (a + s.rate i) • i.facet g = i.facet f) (n) :
    s.pressure a T g n = (⟪f,n⟫_ℂ).re := by
  rw [pressure,s.mist_sum ht,band_inner hg,Finset.mul_sum,
    ← Finset.sum_add_distrib,band_inner hf]
  exact Finset.sum_congr rfl fun i _ => by
    rw [← he,← Complex.coe_smul,inner_smul_left,Complex.conj_ofReal,
      Complex.re_ofReal_mul,add_mul]

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
