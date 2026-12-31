module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ComparisonStatement
import OAI.NumberTheory.Langlands.WD.Grade
public import OAI.NumberTheory.Langlands.WeightMonodromy.WeightMonodromy
public import OAI.NumberTheory.Langlands.WD.Fss
import OAI.NumberTheory.Langlands.WD.MapFiltration
import OAI.NumberTheory.Langlands.WD.MapFss
import OAI.NumberTheory.Langlands.WD.FssBasic
import OAI.NumberTheory.Langlands.FRep.Basic
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.ArithmeticGeometry.Langlands.CycloRes
import OAI.NumberTheory.Langlands.CycloFrob
import OAI.NumberTheory.Langlands.FRep.RootsMap
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Exact local compatibility with semisimplicity

P8 thm:comparison. Extend the compatible families theorem with local purity and
semisimplicity results. `comparison` is the stronger P7 result of this project,
covering variable coefficient primes and the arithmetic criterion. It deals
with *all possible members matching a reference member*.

`enhancement` applies in particular to all tensor labels and their
Weil–Deligne models: to pass from the models in
`WeightMonodromy.Compatible.model_label` to here use `WD.map_map` to factor
base change through the algebraic closure of ℚ.
In P8, w = -arithWeight.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open WeightMonodromy WeilDegree

structure Enhanced [PeriodRings] [LocalWDData]
    {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal K)) : Prop where
  integral : X.Simple → ∃ r : ℤ, X.arithWeight = r
  model (ι : AlgClosure ℚ →+* QpBar p) (v : FinPlace K)
    (M : WD (AlgClosure ℚ) (LocalWeil v.Comp)) :
    (M.map ι).Iso (X.wd v) →
    (∀ g, Module.End.IsSemisimple (M.r.ρ g)) ∧
    (X.Simple → ∀ g j, ∀ x ∈ (M.gr j).roots g,
      HasAllNorm x ((v.q : ℝ) ^ ((deg g : ℝ) * (X.arithWeight - (j : ℝ)) / 2)))

structure ExactLocalCompatibilityPlus [PeriodRings] [LocalWDData] : Prop where
  comparison : ExactLocalCompatibility
  enhancement {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal K)) :
    X.Geometric → X.Semisimple → Enhanced X

theorem exactLocalCompatibilityPlus [PeriodRings] [LocalWDData]
    [ExactLocalCompatibility] [GlobalWeightMonodromy]
    (fss : ∀ {K : Type} [Field K] [NumberField K] {p : ℕ} [Fact p.Prime]
        (X : FRep (QpBar p) (AbsGal K)),
      X.Geometric → X.Semisimple → ∀ v, (X.wd v).Fss) :
    ExactLocalCompatibilityPlus where
  comparison := inferInstance
  enhancement X h s := by
    refine ⟨(_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.weight h).weight_int, ?_⟩
    intro ι v M i
    have hM : M.Fss := by
      rw [← WD.fss_map_iff ι, i.fss_iff]
      exact fss X h s v
    refine ⟨fun g => hM.ρ g, ?_⟩
    intro hs g j x hx
    have e := (WD.map_gr M ι j).trans (i.gr j)
    apply (hasAllNorm_map_iff ι).mp
    apply ((_root_.OAI.NumberTheory.Langlands.WeightMonodromy.GlobalWeightMonodromy.atPlace h v).pure hs).graded g j
    rw [← e.roots, FRep.roots_map]
    exact Multiset.mem_map.mpr ⟨x,hx,rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands

open _root_.Filter

variable {F : Type} [Field F] [NumberField F] (a : FRep.TraceMember F)

/-- Equation family-size: `z` gives common degree-one traces. -/
@[expose]
def FamilySize (z : FinPlace F → AlgClosure ℚ) : Prop :=
  ∃ (d : ℤ) (E : IntermediateField ℚ (AlgClosure ℚ)),
    FiniteDimensional ℚ E ∧
    ∃ m : ℕ, 0 < m ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ᶠ v in degreeOne F, ∃ t : E, t.val = (v.q : AlgClosure ℚ)^d * z v ∧
        IsIntegral ℤ ((m : AlgClosure ℚ) * t.val) ∧
        ∀ σ : E →+* ℂ, ‖σ t‖ ≤ B * (v.q : ℝ)^C

private theorem trace_twist (d : ℤ) :
    ∀ᶠ v in degreeOne F, (a.X.tate d).aFrobTrace v =
      (v.q : QpBar a.p)^d * a.X.aFrobTrace v := by
  apply eventually_degreeOne_iff.mpr
  filter_upwards [FinPlace.tendsto_q_cofinite.eventually (eventually_gt_atTop a.p)]
    with v hv hq
  have h : (resChar v.Comp).val ≠ a.p := by
    rw [v.resChar_comp, ← hq]
    exact hv.ne'
  unfold FRep.aFrobTrace FRep.tate

  rw [FRep.char_twist, cycloPow, cycloPowOver_apply', FinPlace.aFrob, cycloQ_galMap,
    cycloQ_aFrob h, map_natCast, v.resCard_comp]

theorem arithmetic_iff (z : FinPlace F → AlgClosure ℚ)
    (h : ∀ᶠ v in degreeOne F, a.X.aFrobTrace v = a.ι (z v)) :
    a.X.Arithmetic a.ι ↔ FamilySize z := by
  have g (d : ℤ) : ∀ᶠ v in degreeOne F,
      (a.X.tate d).aFrobTrace v = a.ι ((v.q : AlgClosure ℚ)^d * z v) := by
    filter_upwards [trace_twist a d, h] with v hv he
    rw [hv, he, map_mul, map_zpow₀, map_natCast]
  constructor
  · rintro ⟨d,E,C,fin,hC,m,hm,B,hB,s⟩
    refine ⟨d,E,fin,m,hm,C,hC,B,hB, ?_⟩
    filter_upwards [s, g d] with v hs hv
    obtain ⟨t,ht,he,I,N⟩ := hs
    refine ⟨⟨t,ht⟩, a.ι.injective (he.symm.trans hv), I, ?_⟩
    rw [← allNormLe_iff, ← allNormLe_map_iff E.val]
    exact N
  · rintro ⟨d,E,fin,m,hm,C,hC,B,hB,s⟩
    refine ⟨d,E,C,fin,hC,m,hm,B,hB, ?_⟩
    filter_upwards [s, g d] with v hs hv
    obtain ⟨t,he,I,N⟩ := hs
    exact ⟨_, t.property, hv.trans (congrArg a.ι he.symm), I,
      (allNormLe_map_iff E.val).mpr (allNormLe_iff.mpr N)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
