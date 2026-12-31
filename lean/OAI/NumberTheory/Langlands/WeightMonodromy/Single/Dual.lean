module

public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.GeoTate
import OAI.NumberTheory.Langlands.FRep.Weight
import OAI.NumberTheory.Langlands.FRep.WeightTate
import OAI.NumberTheory.Langlands.RootBound
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.FRep.Tate
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Arithmetic bound for the dual twisted
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Single

open FRep _root_.Filter
open scoped ComplexConjugate

variable {F : Type} [Field F] [NumberField F]
  {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}
  {ι : AlgClosure ℚ →+* QpBar p} {E : IntermediateField ℚ (AlgClosure ℚ)}
  {w : ℤ}

private theorem inv {q : ℕ} (hq : 0 < q) {x : QpBar p}
    (n : HasAllNorm x ((q : ℝ) ^ ((w : ℝ) / 2))) (b : IsIntegral ℤ x) :
    IsIntegral ℤ ((q : QpBar p) ^ w * x⁻¹) := by
  obtain ⟨σ⟩ := exists_padic_complex_equiv p
  let i : QpBar p →+* ℂ := σ.toRingHom
  have hn := (n.map i).norm
  have e : i ((q : QpBar p) ^ w * x⁻¹) = conj (i x) := by
    have h : i x ≠ 0 := norm_pos_iff.mp (by rw [hn]; positivity)
    rw [map_mul,map_inv₀,map_zpow₀,map_natCast,← div_eq_mul_inv,div_eq_iff h,
      Complex.conj_mul', ← Complex.ofReal_pow, hn, ← Real.rpow_mul_natCast (by positivity)]
    norm_num
  apply (isIntegral_algHom_iff i.toIntAlgHom i.injective).mp
  rw [show i.toIntAlgHom _ = _ from e]
  exact b.map ((starRingEnd ℂ).comp i).toIntAlgHom

public theorem dual_tate [RecognitionTheorem] (hx : X.TraceOK) (hw : X.GoodWeight w)
    (b : X.IntegralBound ι E ((w : ℝ) / 2)) :
    (X.dual.tate w).IntegralBound ι E ((w : ℝ) / 2) := by
  have r := RecognitionTheorem.arithmetic hx b.arithmeticBound
  have h : (X.dual.tate w).GoodWeight w := by
    simpa only [show -w + 2*w = w by ring] using hw.dual.tate w
  refine integralBound_iff.mpr ⟨b.finite,b.nonneg,TraceField.tate w ?_,traceGrowth_of_roots ?_⟩
  · apply Filter.Eventually.filter_mono degreeOne_le_cofinite
    filter_upwards [hx.eventually_bigGood] with v hv
    apply descent_aFrobTrace_of_roots
    rw [aFrobRoots,roots_dual]
    intro j hj
    exact ((r.roots hv) j hj).inv
  · apply Filter.Eventually.filter_mono degreeOne_le_cofinite
    filter_upwards [hw,h,hx.eventually_bigGood,
      tendsto_bigGoodPrime.eventually (eventually_cofinite_ne p)] with v hw h hv hp x hx
    refine ⟨?_,(h x hx).le⟩
    rw [aFrobRoots_tate _ _ hp,aFrobRoots,roots_dual] at hx
    obtain ⟨_,ho,rfl⟩ := Multiset.mem_map.mp hx
    obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp ho
    exact inv (one_pos.trans v.one_lt_q) (hw y hy) (r.integral _ hv y hy)

end OAI.NumberTheory.Langlands.WeightMonodromy.Single
