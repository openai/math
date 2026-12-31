module

public import OAI.NumberTheory.Langlands.WeightMonodromy.AwayTheorem
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.WD.Spectra
import OAI.NumberTheory.Langlands.WD.PureOps
import OAI.NumberTheory.Langlands.FinPlace.Residue

/-!
# prop:away
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open FRep WeilDegree LocalWeil

variable [PeriodRings] [LocalWDData]

@[expose] def AwayEffective : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal F)}, X.Geometric → X.Simple → X.Effective →
    (∃ w : ℕ, X.arithWeight = w) ∧
    (∀ ι : AlgClosure ℚ →+* QpBar p,
      ∃ E : IntermediateField ℚ (AlgClosure ℚ), FiniteDimensional ℚ E ∧ ∀ v, X.Good v →
        (∀ n, ∃ a ∈ E, IsIntegral ℤ a ∧ (X.charpoly v.aFrob).coeff n = ι a) ∧
        ∀ x ∈ X.aFrobRoots v, HasAllNorm x ((v.q : ℝ) ^ ((X.arithWeight : ℝ) / 2))) ∧
    ∀ v : FinPlace F, v.p.val ≠ p → ∀ g : LocalWeil v.Comp, deg g = 1 → ∀ j,
      ∀ x ∈ ((X.wd v).gr j).roots g,
        IsIntegral ℤ x ∧ HasAllNorm x ((v.q : ℝ) ^ (((X.arithWeight : ℝ)-j)/2))

theorem Result.effective [GoodPrimeTheorem] [AwayTheorem] : AwayEffective := by
  intro F _ _ p _ X hx sx he
  have r := AwayTheorem.away hx sx
  refine ⟨(GoodPrimeTheorem.simple hx sx).weight_nat he,fun ι => ?_,fun v hv g hg j x hr => ?_⟩
  · obtain ⟨E,fd,hf⟩ := r.field ι
    exact ⟨E,fd,fun v hv => ⟨(hf v hv).coeff_integral
      (X.charpoly_monic _) (X.splits_charpoly _) (r.integral he v hv),r.weight v hv⟩⟩
  · exact ⟨r.integral_wd he v hv g (by rw [hg]; decide) x
      (Multiset.mem_of_le ((X.wd v).roots_gr_le j g) hr),
      by simpa [hg,q_eq,v.resCard_comp] using (r.pure v hv).hasAllNorm hr⟩

end OAI.NumberTheory.Langlands.WeightMonodromy
