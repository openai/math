module

public import OAI.NumberTheory.Transcendence.Modularity.Classicality.Spec
import OAI.NumberTheory.Transcendence.Modularity.Classicality.RecognizeCongruence
import OAI.NumberTheory.Transcendence.Modularity.Classicality.Growth
import OAI.NumberTheory.Transcendence.Modularity.Classicality.Regular

/-!
# Recognize assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity

open UpperHalfPlane ModularForm MixedTate.Modular CongruenceSubgroup Filter Matrix ModularGroup
open scoped MatrixGroups

namespace Classicality.Recognize

local notation "SLZ" => SL(2, ℤ)
local notation "κ" => (2 : ℤ)

private theorem extract [Extraction] {a : ℕ → ℂ} {t d} {f : ℍ → ℂ}
    (a1 : a 1 = 1) (hr : Recurs a t d) (hf : HasQ 1 f a)
    (hc : ∀ γ : SLZ, IsZeroAtImInfty (f ∣[κ] γ))
    {N : ℕ} [NeZero N] (hg : InvAt κ (Gamma1 N) f) : Realized t d := by
  have gg : Global κ f := {
    holo := hf.holo one_pos
    cusp := fun h => (OnePoint.isZeroAt_iff_forall_SL2Z h).mpr fun γ _ => hc γ
    inv := ⟨_, inferInstance, hg.mono (gamma_le_gamma1 N)⟩
  }
  have e : coeff (gg.bundle hg) = a := funext fun n =>
    (hasQ (gg.bundle hg)).unique hf one_pos n
  refine Extraction.cusp (gg.bundle hg) (fun h => ?_) (by rwa [e])
  have ef : f = 0 := congrArg DFunLike.coe h
  rw [ef] at hf
  exact one_ne_zero (a1.symm.trans (hf.coeff_zero one_pos _))

theorem assemblyStep [Extraction] : Recognize where
  sum a1 hr u _ hs hc fin := by
    obtain ⟨_,_,hg⟩ := congruence fin hs hr u
    exact extract a1 hr hs hc hg
  finite a0 a1 growth hr u fin := by
    have hs := series_expansion a0 growth
    obtain ⟨_,_,hg⟩ := congruence fin hs hr u
    exact extract a1 hr hs (fun γ => slash_tendsto a0 growth γ hg) hg

end Classicality.Recognize
end OAI.NumberTheory.Transcendence.Modularity
