module

public import OAI.NumberTheory.Langlands.MGL.ArchAPI
import OAI.NumberTheory.Langlands.MGL.TW.ArchProof
import OAI.NumberTheory.Langlands.MGL.TW.Geometry
import OAI.NumberTheory.Langlands.MGL.MirabolicClosure
import OAI.LieTheory.Langlands.HaarClosure
import OAI.NumberTheory.Langlands.VecHeight
import OAI.NumberTheory.Langlands.MGL.Level
import OAI.NumberTheory.Langlands.Adele.Minkowski
import OAI.NumberTheory.Langlands.ConductorBasic
import OAI.NumberTheory.Langlands.GlobalCharacterTheory
import OAI.NumberTheory.Langlands.HilbRep.ASlope
import OAI.NumberTheory.Langlands.LieAlg.LieExp

/-! # Closure: HaveArchDecay -/

namespace OAI.NumberTheory.Langlands.MGL

open LieTheory.Langlands

variable (F : Type) [Field F] [NumberField F]

open TW _root_.NumberField Filter
open scoped NNReal

lemma extras : Extras F where
  exists_psi := ⟨_, Adele.stdCharacter_isGlobal F⟩
  short {n} hn := by
    have : NeZero n := ⟨hn.ne'⟩
    exact Adele.minkowski F n
  compact {n} := by exact isCompact_adelK n F
  vector := Adele.continuous_vecHeight
  cond {ψ} h := by
    refine ⟨fun w => h.loc_ne_one _, fun d hd => ?_⟩
    let r (w : FinPlace F) := -(ψ.loc w).conductor - (levelOrd w d : ℤ)
    let b (w : FinPlace F) := (resCard w.Comp : ℝ≥0) ^ (-r w)
    refine ⟨fun w => max 1 (b w : ℝ), fun _ => le_max_left .., ?_, fun w a ha => ?_⟩
    · filter_upwards [eventually_levelOrd hd.ne', h.eventually_conductor_eq_zero] with w ho hc
      simp [b, r, ho, hc]
    · rw [uvol_eq_modulus]
      refine le_max_of_le_right (NNReal.coe_le_coe.mpr (mem_ordBall_iff_modulus.mp ?_))
      apply (AddCharacter.forall_ordBall_mul (h.loc_ne_one w.toPlace) _).mp
      intro x hx
      rw [mul_comm]
      apply ha x
      rw [← WithTop.coe_natCast]
      exact hx

lemma smooth_flow : SmoothFlow F where
  flow π m φ := by
    constructor
    · exact continuous_induced_rng.mpr (π.continuous_aρ_apply
        (continuous_ofArch.comp (φ.continuous.comp continuous_fst))
        continuous_snd.subtype_val)
    · intro u
      obtain ⟨X, e⟩ := LieAlg.exists_exp_smul (φ.comp u)
      refine ⟨π.adρLevel X, (π.adρLevel X).continuous, fun v => ?_⟩
      change Tendsto (fun t : ℝ => t⁻¹ • (π.archLevel ((φ.comp u) (.ofAdd t)) v - v)) _ _
      simpa only [e] using (π.tendsto_adρLevel X v)

public theorem haveArchDecay : HaveArchDecay F := by
  have := haveMirabolic F
  have := haveUnipotentDHaar F
  have := geometry F
  have := extras F
  have := smooth_flow F
  exact arch_main F

end OAI.NumberTheory.Langlands.MGL
