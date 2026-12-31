module

public import OAI.NumberTheory.Langlands.ComparisonAPI
public import OAI.NumberTheory.Langlands.WeightMonodromy.Exact.Good
public import OAI.NumberTheory.Langlands.WeightMonodromy.Normalization
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.Labelled
import OAI.NumberTheory.Langlands.FRep.Conjugate
import OAI.NumberTheory.Langlands.WeightMonodromy.WDFields.Fields
import OAI.NumberTheory.Langlands.FRep.ArithmeticBasic
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GlobalBasic
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.TraceBasic
import OAI.NumberTheory.Langlands.SameRoots
import OAI.NumberTheory.Langlands.FRep.OK
import OAI.NumberTheory.Langlands.RootsBase
import OAI.NumberTheory.Langlands.FRep.Subrep

/-!
# The effective blocks

Write any member with bounded traces as in prop:trace(i). Uses the arithmetic
criterion, weight blocks and weight-monodromy, and label recovery—in particular
on the dual twisted by the good weight for the Hodge upper bound.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Exact

open FRep

variable [PeriodRings] [LocalWDData] [LocalWDTheory]
variable {F : Type} [Field F] [NumberField F]
variable {p : ℕ} [Fact p.Prime] {X : FRep (QpBar p) (AbsGal F)}

variable [LabelledAPI] {ι : AlgClosure ℚ →+* QpBar p}
variable {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

/-- Elementary split-prime filter input. -/
@[expose] def SplitDegree : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], splitGenericPlaces F ≤ degreeOne F

variable (split : SplitDegree)
include split

omit [LocalWDData] [LocalWDTheory] in
private lemma effective (h : X.Geometric) (b : X.ArithmeticBound ι E β) : X.Effective := by
  obtain ⟨m, hm, _, _, g⟩ := b.growth
  exact (LabelledAPI.effective_iff h (degreeOne F) (split F)
    degreeOne_le_cofinite).mpr ⟨m, hm, g.mono fun _ hv => hv.1⟩

omit [LocalWDData] [LocalWDTheory] in
private lemma range [GeoAPI] (h : X.Geometric) (b : X.IntegralBound ι E β)
    {w : ℤ} (hw : X.GoodWeight w) : X.HTRange 0 w := by
  obtain ⟨_, bd⟩ := b.conjugate_dual hw
  have up := effective split (h.dual.tate w) bd.arithmeticBound
  intro τ i hi
  refine ⟨effective split h b.arithmeticBound τ _ hi, ?_⟩
  have hd : -i + w ∈ (X.dual.tate w).ht τ := by
    rw [h.dual.ht_tate, h.ht_dual]
    exact Multiset.mem_map.mpr ⟨-i, Multiset.mem_map.mpr ⟨i, hi, rfl⟩, rfl⟩
  have := up τ _ hd
  omega

variable [GlobalWeightMonodromy] [ExactComparison]

private lemma coeffs (h : X.Geometric) (s : X.Semisimple)
    (b : X.ArithmeticBound ι E β) (v : FinPlace F) (hv : X.Good v) (i : ℕ) :
    ∃ x ∈ E, IsIntegral ℤ x ∧ (X.charpoly v.aFrob).coeff i = ι x := by
  have hr := ExactComparison.rational h s b.traceField v
  have roots : RootsOver ι E (X.aFrobRoots v) := by
    rw [← h.wd_roots_frob hv]
    exact WDFields.roots hr _
  have hi : ∀ x ∈ X.aFrobRoots v, IsIntegral ℤ x := by
    rw [← h.wd_roots_frob hv]
    exact (_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).effective (effective split h b) _ (by simp)
  exact roots.coeff_integral (X.charpoly_monic _) (IsAlgClosed.splits _) hi i

variable [GoodPrimeConsequences] [GeoAPI] [WeightTheorem] [ArithmeticCriterion]

lemma decompose (a : TraceMember F) (b : a.X.ArithmeticBound a.ι E β) :
    EffectiveDecomposition a E β := by
  have h := ArithmeticCriterion.geometric a.ok b.arithmetic
  have d := WeightTheorem.weighted a.ok b
  have g (w : ℕ) : (a.X.weightBlock w).Geometric := h.of_embeds (embeds_sub ..)
  exact {
    geometric := h
    decomposition := d
    good := fun _ hv _ => hv.sub _
    weight := fun w v hv => weight_good (g w) _ hv
      (pure_of_goodWeight (g w) _ (d.weight w) v)
    coeff := fun w => coeffs split (g w) (a.ok.of_embeds (embeds_sub ..)).semisimple
      (d.bound w).arithmeticBound
    coeff_member := coeffs split h a.ok.semisimple b
    ht := fun w => ⟨g w, range split (g w) (d.bound w) (d.weight w)⟩
  }

end OAI.NumberTheory.Langlands.WeightMonodromy.Exact
