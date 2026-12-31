module

public import OAI.NumberTheory.Langlands.AutoFamily.AutoModel
public import OAI.NumberTheory.Langlands.RS.Gamma
public import OAI.NumberTheory.Langlands.NonarchAdmissibility
public import OAI.NumberTheory.Langlands.ArchIndCore
public import OAI.NumberTheory.Langlands.RS.Coupling
public import OAI.NumberTheory.Langlands.ArchRS.Independent
public import OAI.NumberTheory.Langlands.ArchRS.ArchRSFE
public import OAI.NumberTheory.Langlands.Arch.PrincipalWh.Principal
public import OAI.NumberTheory.Langlands.RSCompletion
public import OAI.NumberTheory.Langlands.FiniteRS.GCDTest
public import OAI.RepresentationTheory.Langlands.GK.API
public import OAI.NumberTheory.Langlands.BZ.BasicTheory
import OAI.NumberTheory.Langlands.ArchIndCenter
import OAI.NumberTheory.Langlands.ArchRS.PointFE
import OAI.NumberTheory.Langlands.StdCharacterLocal
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.BZ.Model
import OAI.NumberTheory.Langlands.BZ.Central
import OAI.NumberTheory.Langlands.FiniteRS.IsMeasure
import OAI.NumberTheory.Langlands.Arch.ArchWhittakerTransfer

/-!
# Local test and uniqueness inputs for packet couplings
-/

public section

namespace OAI.NumberTheory.Langlands.RS

open RepresentationTheory.Langlands

variable {n m : ℕ} {K : Type} [NontriviallyNormedField K] [LocalFld K]

section Arch

open Arch ArchRS

variable [IsArch K] [PrincipalWh]

theorem whUnique_arch {π : HilbRep (MGL n K)} {χ : Fin n → LocalChar K}
    (h : (principal χ).SmoothTo π) {ψ : AddCharacter K} (hψ : ψ ≠ 1) :
    π.archFiber.WhUnique ψ := by
  intro L hL hn M hM
  rw [HilbRep.isWh_arch_iff] at hL hM
  exact (PrincipalWh.unique χ).transfer h ψ hψ _ hL hn _ hM

end Arch

section Arch

open Arch ArchRS
attribute [local instance low] archAlgebra LocalFld.finiteDimensional

variable [IsArch K] [IntegralFE] [MeasurableSpace K] [BorelSpace K]

theorem pairTest_arch [HasArchInd] (b : Balanced) {π : HilbRep (MGL (b.rank m) K)}
    {χ : Fin (b.rank m) → LocalChar K} (hχ : (principal χ).SmoothTo π)
    {σ : HilbRep (MGL m K)} {τ : Fin m → LocalChar K}
    (hτ : (principal τ).SmoothTo σ) :
    PairTest b (stdCharacter K) π.archFiber σ.archFiber 1 (rawGamma χ τ) := by
  intro L S hL hS h₁ h₂
  refine ⟨(∏ j, τ j) (-1), ?_, ?_⟩
  · intro x
    change S (σ.sρ _ x) = _ * S (σ.sρ 1 x)
    have hs : σ.sρ (-1) x = ((∏ j, τ j) (-1) : ℂ) • x := by
      have e : MGL.scalar (Fin m) (-1 : Kˣ) = -1 := by ext; simp [MGL.scalar]
      rw [← e]
      ext
      exact hτ.scalar (principal_scalar τ _) _
    rw [hs, map_one, map_smul]
    rfl
  rw [HilbRep.isWh_arch_iff] at hL hS
  intro s
  have he : (b.signed m ((∏ j, τ j) (-1)) (rawGamma χ τ) : Mer) = factor χ τ := by
    simp [Balanced.signed, factor]
  rw [he]
  by_cases hb : b = .equal
  · subst b
    obtain ⟨x, y, _, _, φ, _, I, hI, h⟩ :=
      IntegralFE.at_point (stdCharacter_isStd K) hχ hτ hL h₁ hS h₂ s
    have hn : I ≠ 0 := by
      rintro rfl
      change meromorphicOrderAt 0 s ≤ 0 at hI
      simp at hI
    refine ⟨x, y, φ, isLocalSB_iff_of_real.mpr ⟨_, rfl⟩, .ofMer I hn, fun _ => ?_, h⟩
    rw [MerUnits.ord_one, ← WithTop.coe_le_coe, ← MerUnits.meromorphicOrderAt_eq]
    exact hI
  · obtain ⟨x, y, _, _, φ, _, I, hI, h⟩ := IntegralFE.exists_ne b hχ hτ hL h₁ hS h₂
    exact ⟨x, y, φ, isLocalSB_iff_of_real.mpr ⟨_, rfl⟩, .ofMer I hI, by simp [hb], h⟩

end Arch

section Nonarch
open BZ
variable [IsUltrametricDist K] [GK.Theory] {ψ : AddCharacter K}
    {π : SmRep (MGL n K)}

theorem whUnique_nonarch [BasicTheory K] (h : π.Irred) (hψ : ψ ≠ 1) :
    π.fiber.WhUnique ψ := by
  intro L hL h₁ M hM
  rw [SmRep.isWh_iff] at hL hM
  have hn : L.toLinearMap ≠ 0 := fun e =>
    h₁ (ContinuousLinearMap.coe_injective e)
  obtain ⟨c, hc⟩ := GK.Theory.wh_unique h (BasicTheory.admissible h) hψ hL hn hM
  exact ⟨c, ContinuousLinearMap.coe_injective hc⟩

private theorem retrieve [BasicTheory K] (h : π.Irred) (hψ : ψ ≠ 1) {L : π.fiber.V →L[ℂ] ℂ}
    (hL : π.fiber.IsWh ψ L) (h₁ : L ≠ 0) :
    (Irr.ofRep π).Generic ∧
    ∀ W ∈ Whittaker ψ (Irr.ofRep π).rep, ∃ x, π.fiber.coeff L x = W := by
  let l : wh ψ π := ⟨_, SmRep.isWh_iff.mp hL⟩
  have hn : l ≠ 0 := fun e =>
    h₁ (ContinuousLinearMap.coe_injective (congrArg Subtype.val e))
  have hb : wh ψ π ≠ ⊥ := fun e =>
    hn (Subtype.ext ((Submodule.mem_bot ℂ).mp (e.le l.2)))
  rw [Whittaker_congr (Irr.isIso_ofRep h)]
  exact ⟨⟨ψ, hψ, (wh_ne_bot_iff_of_iso (Irr.isIso_ofRep h)).mpr hb⟩,
    fun _ => exists_whFn h (BasicTheory.admissible h) hψ hn⟩

theorem pairTest_nonarch [MeasurableSpace K] [BorelSpace K] [FiniteRS.Theory]
    [Classification K] (hgcd : FiniteRS.GCD.Results K)
    (b : Balanced) (hm : 0 < m) (hψ : ψ ≠ 1)
    {π : SmRep (MGL (b.rank m) K)} (hπ : π.Irred)
    {σ : SmRep (MGL m K)} (hσ : σ.Irred) :
    PairTest b ψ π.fiber σ.fiber
      (FiniteRS.pairL (Irr.ofRep π) (Irr.ofRep σ))
      (FiniteRS.pairGamma ψ (Irr.ofRep π) (Irr.ofRep σ)) := by
  intro L S hL hS h₁ h₂
  refine ⟨(Irr.ofRep σ).central (-1), ?_, ?_⟩
  · intro x
    change S (σ.ρ _ x) = _ * S (σ.ρ 1 x)
    have e : MGL.scalar (Fin m) (-1 : Kˣ) = -1 := by ext; simp [MGL.scalar]
    erw [← e, Irr.hasCentral_ofRep hσ, map_one]
    exact S.map_smul _ x
  obtain ⟨h, hh⟩ := retrieve hπ hψ hL h₁
  obtain ⟨g, hg⟩ := retrieve hσ (by simpa) hS h₂
  intro s
  have hμ := FiniteRS.isMeasure_unipLocalQ m K
  have H := FiniteRS.Theory.balanced b hψ h g hm rfl rfl hμ
  obtain ⟨W, hw, W', hw', φ, hφ, I, hi, ho⟩ := H.point hgcd hm hμ hψ h g s
  obtain ⟨x, rfl⟩ := hh _ hw
  obtain ⟨y, rfl⟩ := hg _ hw'
  obtain ⟨J, hI⟩ := H.fe hw hw' hφ
  obtain rfl := hI.1.unique hi
  refine ⟨x, y, φ, hφ, I, fun he => (ho he).le, ?_⟩
  rwa [Balanced.signed, ← map_pow]

end Nonarch

variable {F : Type} [Field F] [NumberField F]
  [GK.Theory] [HasNonarchAdmissibility]
  [PrincipalDense]

theorem whUnique [BZ.AllBasicTheory] [Arch.PrincipalWh] (π : AutoFamily F n)
    (v : Place F) (ψ : AddCharacter v.Comp) (hψ : ψ ≠ 1) :
    (π.toFamily v).WhUnique ψ := by
  cases v with
  | finite => exact whUnique_nonarch (π _).sm_irred hψ
  | infinite => exact whUnique_arch (ArchRS.smoothTo_rawData (π _)) hψ

theorem pairTest [FiniteRS.Theory] [HasArchInd] [ArchRS.IntegralFE]
    [BZ.AllClassification] (hg : ∀ v : FinPlace F, FiniteRS.GCD.Results v.toPlace.Comp)
    (b : Balanced) [NeZero m]
    (π : AutoFamily F (b.rank m)) (τ : AutoFamily F m) (v : Place F)
    (h : stdCharacter v.Comp ≠ 1) :
    PairTest b (stdCharacter v.Comp) (π.toFamily v) (τ.toFamily v)
      ((π.pair τ).unarch v) (pairGamma (π v) (τ v)) := by
  cases v with
  | finite v =>
    rw [pairGamma_nonarch, EulerData.unarch, EulerData.localFinite, ← v.resCard_comp]
    exact pairTest_nonarch (hg v) b (NeZero.pos _) h (π _).sm_irred (τ _).sm_irred
  | infinite =>
    rw [pairGamma_arch]
    exact pairTest_arch b (ArchRS.smoothTo_rawData (π _)) (ArchRS.smoothTo_rawData (τ _))

end OAI.NumberTheory.Langlands.RS
