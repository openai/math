module

public import OAI.NumberTheory.Langlands.BinaryArch
public import OAI.NumberTheory.Langlands.BinaryNonarch
public import OAI.NumberTheory.Langlands.RS.Binary.BinaryTop
public import OAI.NumberTheory.Langlands.PairProof
public import OAI.NumberTheory.Langlands.RS.StrongProof
public import OAI.NumberTheory.Langlands.ArchGL.GenericAPI
public import OAI.NumberTheory.Langlands.RS.Binary.ArchExtension
public import OAI.NumberTheory.Langlands.UnipPeriodAPI
import OAI.NumberTheory.Langlands.BZ.ClassificationMore
import OAI.NumberTheory.Langlands.HilbDual.GenericIff
import OAI.NumberTheory.Langlands.FlathBasic
import OAI.NumberTheory.Langlands.AdelicRational

/-!
Last proofs for the weak FE, pair theory and strong FE before the closure layer.
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open Langlands RepresentationTheory.Langlands

variable {F : Type} [Field F] [NumberField F]

private theorem rules [FiniteRS.Theory] [FiniteRS.PairTheory] [BZBridge] [Satake.Classify]
    (h : ∀ v : Place F, stdCharacter v.Comp ≠ 1) : FactorRules F where
  pair_comm {n m} _ _ π τ := by
    unfold UCusp.pair
    apply EulerData.ext
    · funext v; exact FiniteRS.PairRoots.symm _ _
    · funext v; rw [AutoFamily.pair_arch, AutoFamily.pair_arch, mul_comm]
    · have hc : π.loc.pairConductor τ.loc = τ.loc.pairConductor π.loc :=
        funext fun _ => FiniteRS.PairFactors.conductor_symm _ _
      rw [AutoFamily.pair_conductor, AutoFamily.pair_conductor, hc, Nat.mul_comm]
  roots π τ v hp ht := pair_roots_spherical _ _ _ hp ht
  comm π τ v := by
    cases v with
    | finite v =>
      rw [pairGamma_nonarch, pairGamma_nonarch]
      exact FiniteRS.Factors.symm (h _) _ _
    | infinite v =>
      rw [pairGamma_arch, pairGamma_arch]
      exact ArchRS.pairGamma_comm _ _
  ratio π τ v hp ht hd :=
    pairGamma_spherical _ _ _ hp ht (h _) hd


theorem pairTheory [ShiftBridge] [ArchGL.Correspondence] [ArchGL.GammaComparison]
    [ArchGL.Genericity] [FiniteRS.PairTheory] [BZBridge] [Satake.Classify]
    [HasNonarchAdmissibility] [BZ.AllClassification]
    (h : DiscriminantLaw F) : PairTheory F where
  law _ _ := pairLaw h
  generic π ht v := by
    cases v with
    | finite v =>
      rw [HilbDual.generic_iff_toIrr]
      exact ((π _).tempered_nonarch.mp (ht _)).generic
    | infinite v =>
      obtain ⟨A, hA⟩ := (π (.infinite v)).tempered_arch.mp (ht _)
      exact (HilbRep.generic_arch _).mpr hA.generic
  tempered_dual π ht v := by
    rw [AutoFamily.dual_apply]
    cases v with
    | finite v =>
      rw [HilbDual.tempered_nonarch, BZBridge.dual,
        BZ.Irr.tempered_dual_iff, ← HilbDual.tempered_nonarch]
      exact ht _
    | infinite v =>
      rw [HilbDual.tempered_arch]
      exact ((π _).tempered_arch.mp (ht _)).dual

theorem strongFE [WeakFE F] [PairTheory F] [HasFlath]
    (h : DiscriminantLaw F) : StrongFE F :=
  strong_of_weak
    (fun π => Place.eventually_iff_finite.mp π.base.eventually_loc_spherical)
    (fun π => by funext v; exact π.base.loc_dual v)
    h.cofinite


open Binary _root_.NumberField Langlands.MGL

theorem seedTheory [HasFlath] [HaveCuspRealization] [CuspDecay] [HaveMirabolic F]
    [HaveUnipotentDHaar F] [LevelRegular F] :
    SeedTheory F := by
  have (n : ℕ) : MeasureTheory.IsProbabilityMeasure (MGL.unipDHaar n F) :=
    ((Blocks.ones n).isPeriod_unipotent F).prob
  intro _ _ _ _ τ σ _ _ he _ hψ
  exact hasSeed τ σ he hψ MGL.detNorm_rat

theorem finite
    [GK.Theory] [BZ.AllClassification] [HasNonarchAdmissibility] [BZBridge]
    [FiniteRS.Theory] [FiniteRS.PairTheory]
    [PrincipalDense] [HasArchMap] [HasArchCell] [Arch.PrincipalWh] [ArchRS.IntegralFE]
    [Satake.Classify] [Satake.Unramified] [Satake.Law]
    [IntegralFactorization F] [CuspGenericity F] [HaveMirabolic F] [HaveGlobalFE F]
    [HaveEisenstein F] [HasFlath]
    (hgc : ∀ v : FinPlace F, FiniteRS.GCD.Results v.toPlace.Comp)
    (ha : ∀ v : InfinitePlace F, ArchPadTheory v.toPlace.Comp)
    (hs : ∀ v : FinPlace F, LowerSurj v.toPlace.Comp)
    {ψ : AddCharacter (Adele F)} (hψ : Standard ψ)
    (h : CuspPackets F) (hg : SeedTheory F)
    (hne : ∀ n, 0 < n → Nonempty (UCusp F n)) :
    WeakFE F ∧ FiniteUpper F ∧ (LowerTests F → FiniteLower F) := by
  have nt (v : Place F) : stdCharacter v.Comp ≠ 1 :=
    hψ.loc v ▸ hψ.nontrivial v
  have hb := h.baseCase hψ (rules nt) (fun _ _ _ _ _ v => pairTest hgc _ _ _ _ (nt v))
  have hp := padding (rules nt) h hψ hg
    ⟨fun v => by have := ha v; exact archPacket,
      fun v => nonarchPacket (hgc v) (nt _) (hs v)⟩
  have hu := upper_of_cases (rules nt) hne hb hp
  exact ⟨weak_of_cases (rules nt) hne hb hp, hu, h.lower hψ hu⟩

end OAI.NumberTheory.Langlands.RS
