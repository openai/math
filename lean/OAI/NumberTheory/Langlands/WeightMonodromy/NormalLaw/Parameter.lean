module

public import OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw.Data
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PureProof
public import OAI.NumberTheory.Langlands.FRep.GlobalAPI
import OAI.NumberTheory.Langlands.FRep.WeightsBasic
import OAI.NumberTheory.Langlands.FRep.FRepClassSimple
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.RootsBasic
import OAI.NumberTheory.Langlands.LocalEulerFactors

/-!
# Normalized Euler law from reciprocity and the spectral theorem
-/

public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw

open PNT EulerData GlobalLanglandsGroup GaloisReciprocity

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)}
  {ι : QpBar p ≃+* ℂ} {w : ℤ} {D : EulerData F}

open FRep in
omit [NumberField F] in
theorem tateRank_dual (hs : X.Semisimple) :
    X.dual.tateRank w = X.tateMult w := by
  unfold FRep.tateMult
  split
  · rename_i hw
    let Y := tateLine F p (w/2)
    change _ = Y.homDim X
    rw [tateRank_homDim _ (even_iff_two_dvd.mpr hw),
      ← (dual_tateLine F p (w/2)).homDim (.refl _),
      (Iso.refl _).homDim (X.dual.ss_iso.mpr hs.dual),
      homDim_dual]
    exact hs.homDim_comm (simple_of_dim_one (dim_tateLine ..)).semisimple
  · rename_i hw
    rw [tateRank, ite_eq_right (fun h => hw (even_iff_two_dvd.mp h))]

@[expose] def LocalInput : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {v : FinPlace F} {D : WD (QpBar p) (LocalWeil v.Comp)},
    D.Unramified →
    D.eulerRoots = D.r.roots (WeilDegree.frob _)⁻¹

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]

@[expose] def AnalyticInput : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F} (P : Param (ZF K e)),
    P.Unitary →
    (∃ ε, P.locFamily.euler.HasFE ε) ∧ P.locFamily.euler.completed.QuotOrderOne

variable [PeriodRings] [LocalWDData] [LocalWDTheory] [GeoAPI]

theorem presents_of_image
    (l : LocalInput) (a : AnalyticInput K)
    {e : ClosureHom ℚ F} {P : Param (ZF K e)}
    (hg : X.Geometric) (hs : X.Semisimple)
    (u : P.Unitary) (i : UnitaryImage X.dual ι w P) :
    Presents (X.dual.pureData ι w) X ι w where
  roots {v} hv := by
    rw [FRep.pureData_roots, l (hg.dual.wd_unramified hv.dual),
      hg.dual.wd_roots_frob_inv hv.dual, FRep.gFrobRoots,
      FRep.roots_dual_eq, FinPlace.gFrob_eq, inv_inv]
    rfl
  admissible := by
    rw [i.translate, ← tateRank_dual hs, ← i.rank]
    obtain ⟨fe, order⟩ := a P u
    have c := i.law.central
    refine ⟨c.tempered, c.continuation, fe, order, ?_, ?_⟩
    · intro z hz
      exact c.poles (by rwa [ord_completedCentered])
    · simpa [ord_completedCentered] using c.right
  onLine := by
    rw [i.translate]
    intro z hz
    exact i.law.central.zeros (by rwa [ord_completedCentered])

theorem presentations
    [Weak K] [PureBridge K] [SatakeAPI K] [LiftAPI K]
    [ArchMatch K] [ArchAPI K] [ParameterRH K]
    (l : LocalInput) (a : AnalyticInput K) : Presentations := by
  intro F _ _ p _ X ι w hg hs hw
  have hd : X.dual.HasWeight ι w := by simpa using hw.dual
  let e := ClosureHom.of (algebraMap ℚ F)
  have h := (Weak.lift K e ι hg.dual).satake
  exact ⟨_, presents_of_image K l a hg hs
    ((h.hasWeight_iff _).mpr hd) (h.image hg.dual hd)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.NormalLaw
