module

public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
public import OAI.NumberTheory.Langlands.TraceAPI
public import OAI.NumberTheory.Langlands.WD.Sub
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.WD.PureBounds

/-!
# Roots on the monodromy coinvariants for real growth rates

For this strengthening of the power-test bound we use the main theorems,
not conversely.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open WeilDegree

variable [PeriodRings] [RecognitionTheorem] [GoodPrimeTheorem]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {α : ℝ}

theorem weight_bound (hg : X.Geometric) (hs : X.Simple) (hb : X.ArithmeticBound ι E α) :
    (X.arithWeight : ℝ) / 2 ≤ α := by
  have ok : X.TraceOK := ⟨hg.1, hg.2, hs.semisimple⟩
  have recX := RecognitionTheorem.arithmetic ok hb
  obtain ⟨v, hv, hw⟩ := (ok.eventually_bigGood.and (GoodPrimeTheorem.simple hg hs).weight).exists
  obtain ⟨x, hx⟩ := FRep.exists_mem_roots hs.dim_pos.ne' v.aFrob
  have hle := (hw x hx).le_of (recX.bound v hv x hx)
  exact (Real.rpow_le_rpow_left_iff (by exact_mod_cast v.one_lt_q)).mp hle

theorem highBound [LocalWDData] [GlobalWeightMonodromy]
    (hg : X.Geometric) (hs : X.Simple) (he : X.Effective) (hb : X.IntegralBound ι E α)
    (v : FinPlace F) (g : LocalWeil v.Comp) (hpos : 0 < deg g)
    (x) (hx : x ∈ (X.wd v).coinv.roots g) :
    IsIntegral ℤ x ∧ AllNormLe x ((v.q : ℝ) ^ ((deg g : ℝ)*α)) := by
  have h := _root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace hg v
  refine ⟨(WD.isIntegral_roots_iff_coinv hpos.le).mp (h.effective he g hpos) x hx, ?_⟩
  apply ((h.pure hs).pure.allNormLe_coinv hpos.le hx).mono
  rw [LocalWeil.q_eq, v.resCard_comp, mul_div_assoc]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast v.one_lt_q.le)
    (mul_le_mul_of_nonneg_left (weight_bound hg hs hb.arithmeticBound) (by positivity))

end OAI.NumberTheory.Langlands.WeightMonodromy
