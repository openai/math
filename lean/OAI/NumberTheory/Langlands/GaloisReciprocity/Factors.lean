module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinMatch
import OAI.NumberTheory.Langlands.WD.WDEuler
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.WD.WDEulerDefs
public import OAI.NumberTheory.Langlands.LocalWDAPI
public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.FRep.FactorsBase
import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.BridgeFactors
import OAI.NumberTheory.Langlands.WD.WDFactorsMap
import OAI.NumberTheory.Langlands.Param.EulerRoots
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.FRepExact

/-!
# Comparison of local determinants with simple factors
-/

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity
open GlobalLanglandsGroup

structure LocalProducts [PeriodRings] [LocalWDData] : Prop where
  factors {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)} {m} :
    X.Geometric → X.HasWeight ι m → ∀ v,
      (X.wd v).euler =
      (X.factors.map fun a => (a.out.wd v).euler).prod

variable [PeriodRings] [LocalWDData] (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  [Weak K] [LiftAPI K] [SatakeAPI K] [FinMatch K]


include K

theorem localProducts [GeoAPI] [LocalWDTheory] : LocalProducts where
  factors {F _ _ p _ ι X m} h w v := by
    let e := ClosureHom.of (algebraMap ℚ F)
    have step {V : FRep (QpBar p) (AbsGal F)} (g : V.Geometric) (u : V.HasWeight ι m) :
        (V.wd v).euler.map ι.toRingHom = ((aut K e ι V).locFin v).euler := by
      rw [← WD.euler_map, ← WD.euler_toParam, FinMatch.toParam (K := K) e g u]
    induction X using FRep.ses_induction with
    | zero Y hz =>
      have i : Y.Iso 0 := (FRep.iso_zero_iff ..).mpr hz
      rw [(h.wd_iso (i.geometric_iff.mp h) i v).euler, (FRep.wd_zero v).euler, i.factors]
      simp
    | step X Y Z ses simpX ih =>
      obtain ⟨g,k⟩ := ses.geometric h
      obtain ⟨u,t⟩ := ses.hasWeight_iff.mp w
      have i : X.Iso (X.irr simpX).out := X.out_cl.symm
      rw [ses.factors, Multiset.map_add, Multiset.prod_add, ← ih k t, simpX.factors,
        Multiset.map_singleton, Multiset.prod_singleton,
        ← (g.wd_iso (i.geometric_iff.mp g) i v).euler]
      have a := ((satake K e ι g).prod (satake K e ι k)).of_char (Y := Y)
        (by rw [ses.char, FRep.char_prod])
      apply Polynomial.map_injective _ ι.toRingHom.injective
      rw [Polynomial.map_mul, step h w, step g u, step k t, a.aut_eq]
      simp [Param.locFin]

end OAI.NumberTheory.Langlands.GaloisReciprocity
