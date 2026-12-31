module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Mask.Construct
public import OAI.ArithmeticGeometry.Langlands.WeilHeightFacts.WeilHeightAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Good.Recovery
import OAI.NumberTheory.Langlands.Dyadic
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Recognition from split primes
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mask

open ArithmeticGeometry.Langlands

open FRep Classical

variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal ℚ)}

open _root_.Filter Real WeilHeightFacts

private theorem absorb (C d : ℝ) (hC : 0 < C) :
    ∀ᶠ v : FinPlace ℚ in cofinite,
      d + C * (1 + Real.log v.q)^C ≤ Real.log v.q ^ (C+1) := by
  have h := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (FinPlace.tendsto_q_cofinite (F := ℚ)))
  filter_upwards [h.eventually (eventually_ge_atTop 1),
    h.eventually (eventually_ge_atTop (|d| + C*2^C))] with v hv hv'
  let l := Real.log v.q
  change 1 ≤ l at hv
  have hl : 0 < l := one_pos.trans_le hv
  change d + C * (1+l)^C ≤ l^(C+1)
  rw [Real.rpow_add_one hl.ne']
  calc
    _ ≤ |d| + C * (2*l)^C := by gcongr; exact le_abs_self d; linarith
    _ ≤ |d| * l^C + C * (2^C * l^C) := by
        rw [mul_rpow (by norm_num) hl.le]
        gcongr
        exact le_mul_of_one_le_right (abs_nonneg _) (one_le_rpow hv hC.le)
    _ = l^C * (|d| + C*2^C) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hv' (by positivity)

private theorem control [WeilHeightFacts] {K : Type} [Field K] {f : ClosureHom ℚ K}
    {ι : AlgClosure ℚ →+* QpBar p} (h : Split X ι f)
    {Y : FRep (QpBar p) (AbsGal ℚ)} (d : ℕ) (t : ∀ v : FinPlace ℚ, Y.aFrobTrace v =
      if v.aFrob ∈ f.range then d * X.aFrobTrace v else 0) : Good.Control Y ι where
  height := by
    obtain ⟨E,hE,C,hC,ht⟩ := h.height
    refine ⟨E,hE,C+1,?_⟩
    filter_upwards [ht,absorb C (Real.log d) hC] with v ht hb
    rw [t]
    split_ifs with hv
    · obtain ⟨⟨x,hx,e⟩,b⟩ := ht hv
      refine ⟨⟨d*x,E.mul_mem (E.natCast_mem _) hx,by rw [e,map_mul,map_natCast]⟩,
        (weilHeight_mul_le (hasAllNorm_natCast d).1 ?_).trans ?_⟩
      · rw [e]
        exact (Algebra.IsAlgebraic.isAlgebraic x).algHom ι.toRatAlgHom
      · rw [weilHeight_natCast]
        exact (add_le_add le_rfl b).trans hb
    · have : 0 ≤ Real.log v.q := Real.log_nonneg (by exact_mod_cast v.one_lt_q.le)
      rw [weilHeight_zero]
      exact ⟨⟨0,E.zero_mem,by rw [map_zero]⟩,by positivity⟩

  denom := by
    obtain ⟨m,hm,S,hS,i⟩ := h.denom
    obtain ⟨u,hu,-⟩ := SampleSet.exists_dyadic S (fun v _ => v.q_rat)
      (by simpa only [FullMass, FinPlace.q_rat,true_and] using hS)
    refine ⟨m,hm,S,u,hu,fun v hv => ?_⟩
    rw [t]
    split_ifs with s
    · rw [mul_left_comm]
      exact (isIntegral_natCast _).mul (i v hv s)
    · rw [mul_zero]
      exact isIntegral_zero

public theorem conclude [WeilHeightFacts] [IndFrobAPI] [TraceTheorem] [WeightTheorem]
    (pole : LT.Pole) (height : LT.Height) : MaskTheorem := by
  intro p _ X ι K _ _ f hc hr h
  obtain ⟨Y,hy,t,m⟩ := construct hc hr f h.normal
  obtain ⟨D,hD,r⟩ := Good.recoverConstituents pole height hy (control h _ t)
  refine ⟨D,hD,fun f => ?_⟩
  obtain ⟨S,hS,u⟩ := r f
  exact ⟨S,hS,fun W hs hi => u W hs (m f hs hi)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Mask
