module

public import OAI.NumberTheory.Langlands.GeoAPI
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocCompatible.Compatible
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.LocSM1.SM1
public import OAI.NumberTheory.Langlands.CoreArchAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.LiftAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.SatakeAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stages
public import OAI.NumberTheory.Langlands.PureAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.PureBridge.Bridge
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Finite
public import OAI.NumberTheory.Langlands.Parameter
import OAI.NumberTheory.Langlands.FRep.FRepSimple
import OAI.NumberTheory.Langlands.FRep.GeoFactors
import OAI.NumberTheory.Langlands.FRep.GeomBasic
import OAI.NumberTheory.Langlands.LocOps
import OAI.NumberTheory.Langlands.FRep.Gamma
import OAI.NumberTheory.Langlands.GaloisReciprocity.Match
import OAI.NumberTheory.Langlands.Param.Artin
import OAI.NumberTheory.Langlands.Param.Factors

/-!
# Pure law from reciprocity
-/

public section

/-!
## Tate rank of the normalized parameter
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.NumberField GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  [PeriodRings] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {P : Param (ZF K e)} {w : ℤ}

theorem Angles.even_of_one_le [ArchAPI K] (ha : Angles ι X P w)
    {s : ℂ} (h : 1 ≤ P.twist s) : Even w := by
  let σ : F →+* ℂ := Classical.ofNonempty
  have hm : 0 ∈ (P.twist s).archWeights σ := by
    obtain ⟨Q,hQ⟩ := exists_add_of_le h
    rw [hQ, Param.archWeights_add, Param.archWeights_one, Multiset.mem_add]
    exact Or.inl (Multiset.mem_singleton_self _)
  rw [Param.archWeights_twist, ha.at_embedding, Multiset.map_map, Multiset.mem_map] at hm
  obtain ⟨a, _, h⟩ := hm
  have : w + 2*a + 0 = 0 := congrArg Prod.fst h
  exact ⟨-a, by omega⟩

variable [Weak K] [LiftAPI K] [SatakeAPI K] [GeoAPI]

theorem Satake.h0_twist (h : Satake ι X P) (hg : X.Geometric) (n : ℤ) :
    (1 : Param (ZF K e)).homDim (P.twist n) = (X.ss.tate n).h0 := by
  rw [← ((h.of_char X.char_ss).tate n).aut_eq, ← (Satake.one K e ι).aut_eq]
  exact (Weak.lift K e ι FRep.geometric_one).homDim
    (Weak.lift K e ι (hg.ss.tate n)) FRep.semisimple_one (X.semisimple_ss.twist _)

theorem Satake.tate_rank [ArchAPI K] (h : Satake ι X P) (hg : X.Geometric)
    (ha : Angles ι X P w) :
    (1 : Param (ZF K e)).homDim (P.twist (w/2)) = X.tateRank w := by
  rw [FRep.tateRank]
  split
  next hw =>
    have hc : (w:ℂ)/2 = (↑(w/2 : ℤ) : ℂ) := by
      rw [Int.cast_div (even_iff_two_dvd.mp hw) (by norm_num)]
      norm_num
    rw [hc]
    exact h.h0_twist hg _
  next hw =>
    rw [← Param.simple_one.mult_eq_homDim, Param.mult_eq_zero]
    intro hm
    exact hw (ha.even_of_one_le (Param.le_of_mem_factors hm))

end OAI.NumberTheory.Langlands.GaloisReciprocity

/-!
## Pure law from parameter RH and reciprocity
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.NumberField GlobalLanglandsGroup

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
  [PeriodRings] {p : ℕ} [Fact p.Prime]
  {X : FRep (QpBar p) (AbsGal F)} {ι : QpBar p ≃+* ℂ}
  {P : Param (ZF K e)} {w : ℤ}

variable [LocalWDData] [PureBridge K] [SatakeAPI K]

theorem Satake.euler (h : Satake ι X P) (hg : X.Geometric) (hw : X.HasWeight ι w) :
    X.pureData ι w = P.locFamily.euler :=
  (PureBridge.aut_eq (K := K) e hg hw).trans (by rw [h.aut_eq])

variable [Weak K] [LiftAPI K] [GeoAPI] [ArchMatch K] [ArchAPI K] [ParameterRH K]

theorem Satake.image (h : Satake ι X P) (hg : X.Geometric) (hw : X.HasWeight ι w) :
    UnitaryImage X ι w (P.twist (w/2)) where
  translate := by rw [ParameterRH.twist, h.euler hg hw]
  rank := h.tate_rank hg (by rw [← h.aut_eq]; exact (ArchMatch.spec (K := K) e hg hw).1)
  law := ParameterRH.law _ ((h.hasWeight_iff _).mpr hw)
    (by rw [← h.aut_eq]; exact (Weak.lift K e ι hg).timeTrivial hw)

variable [LocCompatible K]

theorem Satake.pure (h : Satake ι X P) (hg : X.Geometric) (hw : X.HasWeight ι w)
    (hsupp : (Function.support fun v => (X.wd v).artin).Finite) : X.PureLaw ι w := by
  have hd : Satake ι X.dagger (P.dual.twist 1) := by simpa using h.dual.tate 1
  have gd := hg.dual.tate 1
  have wd : X.dagger.HasWeight ι (-w-2) := by
    apply (hd.hasWeight_iff _).mp
    simpa using ((h.hasWeight_iff _).mpr hw).dual.twist 1
  have u := h.image hg hw
  refine ⟨u.pure, hsupp, u.fe ?_ (by push_cast; ring), ?_⟩
  · have ud := hd.image gd wd
    rw [Param.twist_twist, show (1 : ℂ) + (((-w-2):ℤ):ℂ)/2 = -(w/2) by push_cast; ring] at ud
    rw [Param.dual_twist]
    exact ud
  · obtain ⟨ha,hs⟩ := ArchMatch.spec (K := K) e hg hw
    rw [h.aut_eq] at ha hs
    rw [hd.euler gd wd]
    refine X.gamma_reflection (X.hodgeBlocks ι w) _ _ (sum_ht ha hs h.dim)
      (fun v => (hodge_present v ha hs h.dim).1.plus.symm) (fun _ => rfl) ?_
    intro v
    rw [ParamFamily.euler_arch, Param.locFamily_infinite, Param.locInf_twist,
      show P.dual.locInf v = (P.locInf v).dual from (Param.dual_comp ..).symm]
    exact hodge_dagger_shifts v ha hs h.dim

end OAI.NumberTheory.Langlands.GaloisReciprocity

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open _root_.NumberField GlobalLanglandsGroup _root_.Filter

variable [PeriodRings] [LocalWDData] [FiniteTransfer]
  (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K] [FinMatch K]

include K

theorem support_finite [LocSM1 K]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {ι : QpBar p ≃+* ℂ} {X : FRep (QpBar p) (AbsGal F)} {w : ℤ}
    (hg : X.Geometric) (hw : X.HasWeight ι w) :
    (Function.support fun v => (X.wd v).artin).Finite := by
  change ∀ᶠ v in cofinite, (X.wd v).artin = 0
  let e := ClosureHom.of (algebraMap ℚ F)
  filter_upwards [LocSM1.unram (aut K e ι X)] with v hv
  exact ((finiteCert hg hw v).artin).trans hv.artin

variable [LiftAPI K] [ArchMatch K] [Weak K]

theorem pureBridge : PureBridge K where
  aut_eq := by
    intro F _ _ e p _ ι X w hg hw
    obtain ⟨ha,hs⟩ := ArchMatch.spec (K := K) e hg hw
    have hd := (Weak.lift K e ι hg).satake.dim
    have hc := finiteCert (K := K) (e := e) hg hw
    refine EulerData.ext (funext fun v => (hc v).roots)
      (funext fun v => hodge_shifts v ha hs hd) ?_
    change Real.exp X.logConductor = Real.exp _
    simp only [FRep.logConductor, ParamFamily.logConductor, Param.locFamily_dim,
      Param.locFamily_finite, hd, (hc _).artin]

theorem pureAnalytic [SatakeAPI K] [GeoAPI] [ArchAPI K]
    [ParameterRH K] [LocCompatible K] [LocSM1 K] :
    PureAnalytic where
  law hg hw := by
    let := pureBridge K
    exact (Weak.lift K (.of (algebraMap ℚ _)) _ hg).satake.pure hg hw
      (support_finite K hg hw)

end OAI.NumberTheory.Langlands.GaloisReciprocity
