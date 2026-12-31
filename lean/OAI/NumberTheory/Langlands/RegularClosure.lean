module

public import OAI.NumberTheory.Langlands.AutEmbedding
public import OAI.NumberTheory.Langlands.Spectral
public import OAI.NumberTheory.Langlands.AutoClosure
public import OAI.NumberTheory.Langlands.SpectralConvention.Dictionary
import OAI.NumberTheory.Langlands.HeckeChar.GlobalNormPow
import OAI.NumberTheory.Langlands.MGL.LevelHeight
import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.MGL.Maps
import OAI.NumberTheory.Langlands.RegularProof.RegularProof
import OAI.NumberTheory.Langlands.SpectralConvention.DictionaryProof
import OAI.NumberTheory.Langlands.ReductionClosure
import OAI.LieTheory.Langlands.HaarClosure
import OAI.NumberTheory.Langlands.AutTwist
import OAI.NumberTheory.Langlands.Decomp
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.AutLevel
import OAI.NumberTheory.Langlands.Parametrix.LevelVolume
import OAI.LieTheory.Langlands.FiniteDMClosure

/-!
# Closure: regular representation and cuspidal realization
-/

noncomputable section

namespace OAI.NumberTheory.Langlands

open LieTheory.Langlands

open _root_.MeasureTheory Filter Topology
open MGL
open RegularProof RegularData HilbRep

attribute [local instance] hasFiniteVolume

variable (n : ℕ) (F : Type) [Field F] [NumberField F] [NeZero n]

lemma result : Result toAuto (spaceMeasure n F) := by
  have := finiteDM.{0}
  refine RegularProof.prove (Parametrix.levelVolume n F ?_) HilbRep.exists_level
  refine ⟨Module.finrank ℚ F * n * n, 1, zero_lt_one, fun m hm => ?_⟩
  rw [one_mul]
  exact_mod_cast (levelK_index n F hm.ne').2

attribute [local instance] haveUnipotentDHaar

lemma recenterCusp (τ : UCusp F n) : ∃ t, (τ.shift t).Centered := by
  refine ⟨-τ.central.param.im / n, ?_⟩
  erw [UCusp.centered_iff, UCusp.shift, UCusp.param_central_twist, HeckeChar.param_normPow]
  push_cast
  have hn : (n : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  field_simp
  linear_combination τ.central_param_eq

omit [NeZero n] in
lemma lev (s : ℂ) :
    LevelTrivial ((HeckeChar.normPow F s).comp (classDet n F)) := by
  have h (m : ℕ) (k : MGL n (Adele F)) (hk : k ∈ levelK n F m) :
      HeckeChar.normPow F s (classDet n F k) = 1 := by
    have hmk : (IdeleClass.modulus F (classDet n F k) : ℝ) = 1 := by
      change (IdeleClass.modulus F (IdeleClass.mk F (MGL.det k)) : ℝ) = 1
      rw [IdeleClass.modulus_mk]
      exact detNorm_of_mem_adelK (levelK_le_adelK hk)
    exact Units.ext (by simp [HeckeChar.coe_normPow, hmk])
  refine ⟨?_, fun m _ => h m⟩
  filter_upwards [((isOpen_finLevel n F one_ne_zero).mem_nhds (Subgroup.one_mem _))]
    with k hk
  exact h 1 k hk

public theorem spectralConvention : SpectralConvention.Specification F n := by
  have := haveAutoApprox
  exact SpectralConvention.spec (result n F) (recenterCusp n F)

public theorem haveRegular : HaveRegular := by
  constructor
  intro n F _ _ _
  obtain ⟨-, D, -⟩ := result n F
  exact ⟨D⟩

public theorem haveCuspRealization : HaveCuspRealization := by
  constructor
  · intro F _ _ n _ τ f hf hc v hn he
    obtain ⟨r, D, -, hi, h⟩ := result n F
    obtain ⟨C, hC, -⟩ := h (periodOK n F)
    exact realize_coeff (r _) hC hi τ hf hc v hn he
  · intro F _ _ n _ τ
    obtain ⟨r, D, -, -, h⟩ := result n F
    obtain ⟨C, hC, -⟩ := h (periodOK n F)
    obtain ⟨t, hc⟩ := recenterCusp n F τ
    exact realize_of_twist_centered (lev n F _) (r _) hC τ _ hc

public theorem haveCuspDecomp_ofDecay [CuspDecay] : HaveCuspDecomp := by
  have := haveAutoApprox
  constructor
  intro n F _ _ _
  obtain ⟨-, D, hn, -, h⟩ := result n F
  obtain ⟨C, hC, -⟩ := h (periodOK n F)
  exact decomp hC (hn _) (fun _ hu hi => (isIso_rep_mkDual hu hi).symm)

end OAI.NumberTheory.Langlands
