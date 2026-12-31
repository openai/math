module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Reed.Probe
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Shape
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GeoWeightsPurity
import OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds.Tip
import OAI.NumberTheory.Langlands.CoefficientComparison
import OAI.NumberTheory.Langlands.FRep.SimpleBase
import OAI.NumberTheory.Langlands.ParamBridge

/-! # Producing the reed -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds

open _root_.NumberField GlobalLanglandsGroup

variable
  {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F]
  {q : Nat.Primes} {n : ℕ}

open Filter

variable (K F q) {p : ℕ} [Fact p.Prime]

theorem reed_exists
    [PeriodRings] [LocalWDData] [GeoWeightPurity]
    [HasCoeff K] [ParamCorr K] [LocMackey K] [ArchAPI K]
    [LiftAPI K] [SatakeAPI K] [Weak K] [Backward K] [ArchMatch K]
    [FinMatch K] [IsobarReciprocity]
    (st : Seed) (hn : Even n) :
    ∃ X : FRep (QpBar p) (AbsGal F), Reed q n X := by
  let e := ClosureHom.of (algebraMap ℚ F)
  obtain ⟨P,h⟩ := exists_shape K e q n st
  obtain ⟨ι⟩ := exists_padic_complex_equiv p
  obtain ⟨X, hg, hs, s⟩ := (Backward.autImage ι h.alg).simple h.simple
  have hd : X.dim = n+1 := s.dim.symm.trans h.dim
  have hw : X.HasWeight ι 0 := (s.hasWeight_iff _).mp (Param.hasWeight_zero.mpr h.unit)
  have wt i : X.HasWeight i 0 := (hg.hasWeight_iff ..).mpr ((hg.hasWeight_iff ..).mp hw)
  have par i v := FinMatch.toParam (K := K) e hg (wt i) v
  have star (i : QpBar p ≃+* ℂ) (v : FinPlace F) (hv : v.p = q) :
      ((X.wd v).map i.toRingHom).toParam = Param.sp 1 n := by
    apply sp_across (f := ι.toRingHom) hn
    rw [par, s.aut_eq, h.fin _ hv]
  refine ⟨X, hg, hs, ?_, hd, ?_, ?_, ?_⟩
  · simpa using GeoWeightPurity.arithWeight_eq hg hw (by omega)
  · intro τ
    have t := ArchMatch.angles K e hg hw τ
    rw [s.aut_eq, h.arch] at t
    let f : ℤ → ℤ × ℂ := fun a => (2*a,0)
    have hf : Function.Injective f := by
      intro a b hab
      have : 2*a = 2*b := congrArg Prod.fst hab
      omega
    apply Multiset.map_injective hf
    simpa [bands,f] using t.symm
  · intro i v hv
    rw [FinMatch.actual (K := K) e i hg hs.semisimple, ← par, star i v hv]
  · intro i
    obtain ⟨π, hp, -⟩ := IsobarReciprocity.cusp hd hs hg (wt i)
    have m : IsobarMatch i X 0 (.of π) := by simpa [IsobarMatch] using hp
    refine ⟨π, ?_, fun v hv => ?_⟩
    · simpa [normalizedRoots] using hp
    · have t := (m.spec hg (wt i)).toParam v
      rwa [Isobar.params_of, normalizedWD, WD.toParam_twist, star i v hv, Int.cast_zero,
        zero_div, Param.twist_zero, eq_comm] at t

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reeds
