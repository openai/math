module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.IsobarProof
public import OAI.NumberTheory.Langlands.Param.ParamGood
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocPlaced.Placed
public import OAI.NumberTheory.Langlands.GeoWeightsPurity

import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.TimeTrivialBasic
import OAI.NumberTheory.Langlands.ParamRoots
import OAI.NumberTheory.Langlands.Param.FactorMap
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.FRep.SimpleBase

/-!
# Every-good theorem on a single arithmetic

Also combines the forward conclusions in the simple case without
requiring a preassigned weight. The statement is simultaneous for
all representations, and with all good primes retained. We follow
the row convention of the manuscripts: dual to our global parameter.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open GlobalLanglandsGroup _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  {p : ℕ} [Fact p.Prime] {ι : QpBar p ≃+* ℂ}
  {X Y : FRep (QpBar p) (AbsGal F)}

variable [Stabilizers K] [HasCoeff K] [PeriodRings]
variable (K e ι)

/-- Forward descent conclusion for positive-rank irreducible X. -/
structure ForwardSpec (X : FRep (QpBar p) (AbsGal F)) (w : ℤ) {n : ℕ}
    (π : UCusp F n) (R : Param (ZF K e)) : Prop where
  weight : -X.arithWeight = ↑w
  satake : ∀ᶠ v in cofinite, π.satake v = normalizedRoots ι X w v
  good {v} : X.Good v → (π.loc v).Spherical ∧ π.satake v = normalizedRoots ι X w v
  unique (τ : UCusp F n) : (∀ᶠ v in cofinite, τ.satake v = normalizedRoots ι X w v) → τ = π
  rowCoeff : R = (coeff K e π).toParam.dual
  rowSimple : R.Simple
  rowTime : R.TimeTrivial
  retained {v} : X.Good v → R.GoodAt v ∧
    ∀ z ∈ frobs K e v, R.roots z = normalizedRoots ι X w v

/-- All simple geometric representations match on this arithmetic. -/
def Simultaneous : Prop :=
  ∀ {X : FRep (QpBar p) (AbsGal F)}, X.Simple → X.Geometric →
    ∃ w, ∃ π : UCusp F X.dim, ∃ R, ForwardSpec K e ι X w π R

variable {K e ι} [HasLoc K]

variable (K) in
class Retention : Prop where
  goodAt {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    (P : Param (ZF K e)) (v : FinPlace F) :
    (P.locFin v).Unramified → P.GoodAt v

omit [HasCoeff K] [PeriodRings] [HasLoc K] in
lemma goodAt_dual {P : Param (ZF K e)} {v : FinPlace F} (h : P.GoodAt v) :
    P.dual.GoodAt v := by
  intro x hx k hk
  change (1, k) ∈ P.dual.ker
  rw [Param.ker_dual]
  exact h x hx k hk

variable [Retention K] [LocPlaced K] [ParamCorr K] [IsobarSatake]

omit [PeriodRings] in
lemma reading (I : Isobar F) (v : FinPlace F) (h : I.Unramified v) :
    (I.globalParam K e).dual.GoodAt v ∧
      ∀ z ∈ frobs K e v, (I.globalParam K e).dual.roots z = I.satake v := by
  have hu := (IsobarSatake.iff_unramified I v).mp h
  rw [ParamCorr.params K e] at hu
  have hg := goodAt_dual (Retention.goodAt (I.globalParam K e) v hu)
  refine ⟨hg, fun z hz => (hg.roots_eq hz (LocPlaced.aFrob_mem e v)).trans ?_⟩
  rw [Param.roots_dual_eq, IsobarSatake.satake I v h, ParamCorr.params K e]
  exact Param.gFrobRoots_eq _ _

variable [LocalWDData] [Corr K]
  [LocCompatible K] [ArchAPI K] [LiftAPI K] [Weak K]
  [ArchMatch K] [FinMatch K] [NormInputs]
  [SatakeAPI K] [LocSM1 K] [GeoWeightPurity]

theorem simultaneous : Simultaneous K e ι := by
  have : IsobarReciprocity := isobarReciprocity_of_inputs K
  intro X hs hx
  have : NeZero X.dim := ⟨hs.dim_pos.ne'⟩
  obtain ⟨w, hw⟩ := hx.simple_weight hs ι
  obtain ⟨π, hπ, hg, hu⟩ := IsobarReciprocity.cusp rfl hs hx hw
  have hm : IsobarMatch ι X w (Isobar.of π) := by simpa [IsobarMatch]
  refine ⟨w, π, ((Isobar.of π).globalParam K e).dual, ?_⟩
  have he := (isobarMatch_iff (K := K) (e := e) hx hw).mp hm
  have hl := Weak.lift K e ι hx
  refine ⟨neg_eq_iff_eq_neg.mpr (hx.arithWeight_eq hw hs.dim_pos), hπ, hg _, hu, ?_, ?_, ?_, ?_⟩
  · rw [Isobar.globalParam, Isobar.coeff_of]
  · rw [he, Param.simple_dual, Param.simple_twist]
    exact hl.simple_iff.mpr hs
  · rw [he]
    exact (hl.timeTrivial hw).dual
  · intro v hv
    have ht := (hm.spec hx hw).good hv
    rw [←ht.2]
    exact reading _ _ ht.1

end OAI.NumberTheory.Langlands.GaloisReciprocity
