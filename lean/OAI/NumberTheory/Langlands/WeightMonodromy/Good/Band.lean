module

public import OAI.ArithmeticGeometry.Langlands.Pack.Prime
public import OAI.NumberTheory.Langlands.SampleSet
import OAI.NumberTheory.Langlands.TraceSample
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# From log-unit band control to a sample
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Good

open ArithmeticGeometry.Langlands

open Finset _root_.Filter Topology

private theorem split (S : Set (FinPlace ℚ)) (t R : ℝ) :
    missingMass S t R ≤ missingMass S (t-R/2) (R/2) + missingMass S (t+R/2) (R/2) := by
  classical
  have e : missingWindow S t R =
      missingWindow S (t-R/2) (R/2) ∪ missingWindow S (t+R/2) (R/2) := by
    ext v
    simp only [mem_union,mem_missingWindow,Set.mem_Icc,←or_and_right]
    refine and_congr_left' ?_
    grind
  rw [missingMass_eq_sum,e,missingMass_eq_sum,missingMass_eq_sum,←sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun v _ =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast v.one_lt_q.le)) (by positivity))

public theorem band (P : Nat.Primes → Prop) {ε : ℝ} (hε : 0 < ε)
    (h : ∀ᶠ T in atTop, ∃ exc : Finset Nat.Primes, Pack.mass exc ≤ Real.exp (-ε*T) ∧
      ∀ p ∈ Pack.band T (T+1), p ∉ exc → P p) :
    SampleSet {v : FinPlace ℚ | P v.p} (fun j => j) := by
  let S := {v : FinPlace ℚ | P v.p}
  refine ⟨fun v _ => v.q_rat,tendsto_natCast_atTop_atTop, fun R _ =>
    Tendsto.comp (g := fun t => missingMass S t R) ?_ tendsto_natCast_atTop_atTop⟩
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (2*R) one_lt_two
  induction n generalizing R with
  | zero =>
    rw [pow_zero] at hn
    have l := tendsto_atTop_add_const_right _ (-R) tendsto_id
    have l' : Tendsto (fun t => Real.exp (-ε*(t + -R))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (l.const_mul_atTop_of_neg (neg_lt_zero.mpr hε))
    apply squeeze_zero' (.of_forall fun t => missingMass_nonneg ..) _ l'
    filter_upwards [l.eventually h] with t ht
    obtain ⟨exc,hb,hP⟩ := ht
    refine le_trans ?_ hb
    let W := missingWindow S t R
    have sub : W.map FinPlace.ratEquiv.toEmbedding ⊆ exc := by
      intro p hp
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hp
      obtain ⟨⟨hv,hv'⟩,-,hm⟩ := mem_missingWindow.mp hv
      by_contra hh
      refine hm (hP v.p (Pack.mem_band.mpr ?_) hh)
      change t + -R ≤ Real.log v.p.val ∧ Real.log v.p.val ≤ t + -R + 1
      rw [←v.q_rat]
      constructor <;> linarith
    have e : missingMass S t R = Pack.mass (W.map FinPlace.ratEquiv.toEmbedding) := by
      rw [missingMass_eq_sum, Pack.mass, sum_map]
      refine sum_congr rfl fun v _ => ?_
      rw [v.q_rat]
      rfl
    rw [e]
    exact sum_le_sum_of_subset_of_nonneg sub fun p _ _ =>
      div_nonneg (Real.log_nonneg (by exact_mod_cast p.property.one_lt.le)) (by positivity)
  | succ n ih =>
    have hh := ih (R/2) (by positivity) (by rw [pow_succ] at hn; linarith)
    refine squeeze_zero (fun t => missingMass_nonneg ..) (fun t => split ..) ?_
    rw [←zero_add (0:ℝ)]
    exact (hh.comp (tendsto_atTop_add_const_right _ (-(R/2)) tendsto_id)).add
      (hh.comp (tendsto_atTop_add_const_right _ (R/2) tendsto_id))

end OAI.NumberTheory.Langlands.WeightMonodromy.Good
