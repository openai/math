module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ZStatement
public import OAI.NumberTheory.Langlands.WeightMonodromy.Result.AwayProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Result.Field
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.WDRoots
import OAI.NumberTheory.Langlands.WD.PureOps

/-!
# The full statement Z:main
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Result

open FRep WeilDegree LocalWeil

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
  {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}

variable [GeoAPI] [GoodPrimeTheorem] [AwayTheorem]

omit [GoodPrimeTheorem] in
private theorem twisted (hx : X.Geometric) (sx : X.Simple)
    {t : ℤ} (he : (X.tate t).Effective)
    {v : FinPlace F} (hv : v.p.val ≠ p) {g : LocalWeil v.Comp} (hg : deg g = 1)
    (x : QpBar p) (hr : x ∈ (X.wd v).r.roots g) :
    IsIntegral ℤ ((v.q : QpBar p) ^ t * x) := by
  refine (AwayTheorem.away (hx.tate t) (sx.twist _)).integral_wd he v hv g
    (by rw [hg]; decide) _ ?_
  rw [(hx.wd_tate t v).r.roots]
  change _ ∈ ((X.wd v).r.tateWeil t).roots g
  rw [roots_tateWeil,hg,one_mul,q_eq,v.resCard_comp]
  exact Multiset.mem_map.mpr ⟨_,hr,rfl⟩

private theorem prove (hx : X.Geometric) (sx : X.Simple) : AwayMainProperties X where
  weight_int := (GoodPrimeTheorem.simple hx sx).weight_int
  cm ι := by
    obtain ⟨E,fd,gal,cm,hf⟩ := field hx (GoodPrimeTheorem.simple hx sx)
      (AwayTheorem.away hx sx).pure ι
    refine ⟨E,fd,gal,cm,fun v hv g hg =>
      (rootsOver_iff_coeff ((X.loc v).charpoly_monic _) ((X.loc v).splits_charpoly _)).mp ?_⟩
    change RootsOver _ _ ((X.loc v).roots _)
    rw [actual_roots (ok hx sx) hv]
    exact hf v hv g hg
  integral a b h v hv g hg := by
    rw [actual_roots (ok hx sx) hv]
    intro x hr
    rw [div_eq_mul_inv]
    refine ⟨twisted hx sx (h.effective_tate hx) hv hg x hr,
      twisted hx.dual sx.dual (h.effective_dual_tate hx) hv hg x⁻¹ ?_⟩
    rw [(hx.wd_dual v).r.roots]
    change _ ∈ (X.wd v).r.dual.roots g
    rw [roots_dual]
    exact Multiset.mem_map.mpr ⟨_,hr,rfl⟩
  pure v hv g hg j x hr := by
    simpa [hg,q_eq,v.resCard_comp] using ((AwayTheorem.away hx sx).pure v hv).hasAllNorm hr
  good v hv g hg := by
    rw [actual_roots (ok hx sx) hv.1]
    exact weight_good (ok hx sx) hv ((AwayTheorem.away hx sx).pure v hv.1) g hg
  semisimple v hv := actual_semi (ok hx sx) hv ((AwayTheorem.away hx sx).fss v hv)

theorem main : AwayMain := fun _ => prove

end OAI.NumberTheory.Langlands.WeightMonodromy.Result
