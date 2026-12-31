module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Pastel
import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Corona.Budget
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PulseFT

/-!
# Finite second-order cost
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


lemma Mode.facet_e_other (i j : Mode L) :
    i.facet j.e = if i = j then i.e else 0 := by
  split
  · subst j; exact i.facet_e
  · rename_i h; simpa using i.facet_ne h j.e

lemma Mode.pastel_strong (i : Mode L) {d : ℝ} (hd : 0 < d) :
    0 < ‖i.facet (i.pastel d)‖ := by
  apply Frame.norm_pos_imp _ (i.continuous_facet _)
  intro eq
  have hp := i.peak_pos
  rw [pastel,star_smul, ← i.twin_e,map_add,map_add,map_smul,map_smul,
    facet_e_other,i.facet_e,facet_e_other] at eq
  have hh := congrArg (fun f : Frame L => (f 1).re) eq
  split_ifs at hh <;> simp [hd.ne',hp.ne'] at hh <;> nlinarith

namespace Corona

theorem tail (s : Corona L) (i : Mode L) : Integrable (fun t => (1+t^2)⁻¹) (s.M i) := by
  obtain ⟨d,hd,B,h⟩ := s.palette (cap_corona s) i
  obtain ⟨sunny',bound⟩ := h d (by simp [abs_of_pos hd])
  rw [s.exact_price ((sunny_edge 1 1).chord sunny'),s.Q_chord] at bound
  have ht := ((ENNReal.le_tsum i).trans bound).trans_lt ENNReal.coe_lt_top
  have hf := i.pastel_strong hd
  have hi : Integrable (power (edge 1 1)) (s.M i) := by
    rw [← s.tariff_iff]
    intro e
    rw [e,ENNReal.top_mul (by positivity)] at ht
    exact lt_irrefl _ ht
  rw [edge_power] at hi
  obtain ⟨c,hc,hc'⟩ := pulsePower_lower (r := 1) one_pos (u := 1) one_pos
  refine (hi.div_const c).mono' (by fun_prop) (ae_of_all _ fun t => ?_)
  change ‖(1 + t^2)⁻¹‖ ≤ pulsePower 1 1 t / c
  rw [Real.norm_of_nonneg (by positivity),inv_eq_one_div, div_le_div_iff₀ (by positivity) hc]
  rw [one_mul, mul_comm]
  exact hc' t

end Corona

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
