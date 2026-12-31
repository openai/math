module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.FinMatch
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
public import OAI.NumberTheory.Langlands.GeoAPI
public import Mathlib.LinearAlgebra.Semisimple
public import OAI.NumberTheory.Langlands.FRep.FRepFactors

import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.FRep.GeoFactors
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.CoefficientComparison

/-!
# Global assembly of the WD comparison

We need only away traces for simple representations: we pass to
coefficient-prime WD comparisons via a companion and cross-prime
exact local compatibility. So after using purity to upgrade the
trace matches, there is no need for an independent exclusion of
Jordan blocks at the coefficient prime (or marked estimates there).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)} {P Q : Param (ZF K e)}
  [PeriodRings] [LocalWDData]

/-- P8 Frobenius semisimplicity (`thm : fss-main`). -/
def FrobeniusSemisimplicity : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    (X : FRep (QpBar p) (AbsGal F)), X.Geometric → X.Semisimple →
    ∀ (v : FinPlace F) (g : LocalWeil v.Comp),
      Module.End.IsSemisimple ((X.wd v).r.ρ g)

variable (ι) (v : FinPlace F)

abbrev LocalActual (X : FRep (QpBar p) (AbsGal F)) (R : Param (LocalWeil v.Comp × SU2)) :=
  ((X.wd v).map ι.toRingHom).cl = R.wd

/-- Needed inputs for the global argument. Consists of WD laws and
instances of the purity and exact compatibility results of P7. -/
structure FinFacts : Prop where
  iso {X Y : FRep (QpBar p) (AbsGal F)} : X.Iso Y → X.Geometric →
    ∀ R, LocalActual ι v X R → LocalActual ι v Y R
  zero : LocalActual ι v 0 0
  prod {X Y : FRep (QpBar p) (AbsGal F)} : X.Geometric → Y.Geometric →
    ∀ R S, LocalActual ι v X R → LocalActual ι v Y S →
      LocalActual ι v (X.prod Y) (R + S)
  semisimple (X : _) (R) : LocalActual ι v X R →
    ∀ g, Module.End.IsSemisimple ((X.wd v).r.ρ g)
  away (X : FRep (QpBar p) (AbsGal F)) (R : Param (LocalWeil v.Comp × SU2)) (w : ℤ) :
    X.Geometric → X.Simple → v.p.val ≠ p →
    X.HasWeight ι w → (R.twist (w/2)).Unitary →
    (∀ g, WeilDegree.deg g < 0 →
      R.weilPart.char g = ι ((X.loc v).char (LocalWeil.toGalois _ g))) →
    LocalActual ι v X R
  reduce (X : FRep (QpBar p) (AbsGal F)) (R : Param (LocalWeil v.Comp × SU2)) (w : ℤ) :
    X.Geometric → X.HasWeight ι w → (R.twist (w/2)).Unitary →
    LocalActual ι v X.ss R → ((X.wd v).map ι.toRingHom).toParam = R
  cross (X : FRep (QpBar p) (AbsGal F)) {q : ℕ} [Fact q.Prime]
      (j : QpBar q ≃+* ℂ) (Y : FRep (QpBar q) (AbsGal F)) :
    X.Geometric → X.Simple → Y.Geometric → Y.Simple →
    (∀ᶠ u : FinPlace F in cofinite, ι (X.aFrobTrace u) = j (Y.aFrobTrace u)) →
    ((X.wd v).map ι.toRingHom).cl = ((Y.wd v).map j.toRingHom).cl

class FinInputs : Prop where
  facts {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
      (ι : QpBar p ≃+* ℂ) (v : FinPlace F) : FinFacts ι v

variable [FinInputs] (K)

theorem frobeniusSemisimplicity [FinMatch K] : FrobeniusSemisimplicity := by
  intro F _ _ p _ X h hs v
  obtain ⟨ι⟩ := exists_padic_complex_equiv p
  let e := ClosureHom.of (algebraMap ℚ F)
  exact (FinInputs.facts ι v).semisimple X _ (FinMatch.actual (K := K) e ι h hs v)

variable (e) [LocCompatible K] [SatakeAPI K] [LiftAPI K] [Weak K]

omit [LocalWDData] [FinInputs] in
private lemma unit {w : ℤ} (h : X.Geometric) (hw : X.HasWeight ι w) :
    (((aut K e ι X).locFin v).twist (w / 2)).Unitary := by
  have hh := ((satake K e ι h).hasWeight_iff w).mpr hw
  rw [← Param.locFin_twist]
  exact hh.comp _

variable [AwayTrace K] [GeoWeightPurity]

private lemma actualAway (h : X.Geometric) (hs : X.Simple) (hv : v.p.val ≠ p) :
    LocalActual ι v X ((aut K e ι X).locFin v) := by
  obtain ⟨w, hw⟩ := h.simple_weight hs ι
  exact (FinInputs.facts ι v).away X _ w h hs hv hw (unit K e ι v h hw)
    (AwayTrace.spec e ι h hv)

variable [ArchMatch K] [Backward K]

private lemma actualSimple (h : X.Geometric) (hs : X.Simple) :
    LocalActual ι v X ((aut K e ι X).locFin v) := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (v.p.val+1)
  let : Fact q.Prime := ⟨hp⟩
  obtain ⟨j⟩ := exists_padic_complex_equiv q
  obtain ⟨_, hw⟩ := h.simple_weight hs ι
  have hi := Backward.autImage j (ArchMatch.angles (K := K) e h hw).lAlg
  obtain ⟨Y, hY, hsY, hm⟩ := hi.simple ((aut_simple_iff K e ι h).mpr hs)
  refine ((FinInputs.facts ι v).cross X j Y h hs hY hsY ?_).trans ?_
  · filter_upwards [(satake K e ι h).trace_arithmetic, hm.trace_arithmetic]
      with u h1 h2 using h1.symm.trans h2
  · rw [← hm.aut_eq]
    exact actualAway K e j v hY hsY (by omega)

variable [GeoAPI]

private lemma actualSS (hs : X.Semisimple) :
    X.Geometric → LocalActual ι v X ((aut K e ι X).locFin v) := by
  have hf := FinInputs.facts ι v
  refine hs.induction
    (P := fun X => X.Geometric → LocalActual ι v X ((aut K e ι X).locFin v))
    ?_ ?_ ?_
  · intro X Y he ih hY
    have hx := he.geometric_iff.mpr hY
    rw [((satake K e ι hx).of_iso he.symm).aut_eq]
    exact hf.iso he hx _ (ih hx)
  · intro _
    rw [(Satake.zero K e ι).aut_eq]
    simpa using hf.zero
  · intro X Y hs _ ih h
    obtain ⟨hx, hy⟩ := FRep.geometric_prod_iff.mp h
    rw [((satake K e ι hx).prod (satake K e ι hy)).aut_eq]
    simpa using hf.prod hx hy _ _ (actualSimple K e ι v hx hs) (ih hy)

/-- Full finite comparison by pre-existing matches at a different
coefficient prime and comparison of *actual* WD. -/
theorem finMatch : FinMatch K where
  actual e _ _ ι _ h hs v := actualSS K e ι v hs h
  toParam := by
    intro F _ _ e p _ ι X w h hw v
    apply (FinInputs.facts ι v).reduce X _ w h hw (unit K e ι v h hw)
    rw [← ((satake K e ι h).of_char X.char_ss).aut_eq]
    exact actualSS K e ι v X.semisimple_ss h.ss

end OAI.NumberTheory.Langlands.GaloisReciprocity
