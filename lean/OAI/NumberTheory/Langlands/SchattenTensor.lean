module

public import OAI.NumberTheory.Langlands.Schatten.RankOne
public import OAI.NumberTheory.Langlands.Schatten.HS.HSHilbert
public import OAI.NumberTheory.Langlands.Schatten.Products
public import OAI.NumberTheory.Langlands.PTensor.HTensorCompare
import OAI.Analysis.Langlands.AntilinearIsometricInvolutions
import OAI.NumberTheory.Langlands.HTensor.HTensorIsometry
import OAI.NumberTheory.Langlands.Schatten.Columns
import OAI.NumberTheory.Langlands.Schatten.Limits
import OAI.NumberTheory.Langlands.Schatten.Singular

/-!
# Identifying tensor products with operator ideals

For the projective tensor product we use the approximation property comparison to
the Hilbert tensor product (for injectivity), and singular expansion (for the norm).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Schatten

variable {𝕜 X E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    (j : X ≃ₗᵢ⋆[𝕜] E)
    (F : Type*) [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

namespace HTensor

open Analysis.Langlands

/-- Hilbert tensor as Hilbert-Schmidt operators. -/
def hs : X ⊗₂[𝕜] F ≃ₗᵢ[𝕜] HS 𝕜 E F :=
  .ofSurjective (liftIso (fun x y => HS.rankOne 𝕜 y (j x)) (by
    intro x x' y y'
    rw [HS.inner_rankOne_left, HS.val_rankOne, InnerProductSpace.rankOne_apply,
      inner_smul_right]
    have := anti_inner_map_map j.toLinearIsometry x' x
    rw [inner_conj_symm] at this
    exact congrArg (· * _) this)) (by
      intro T
      induction T using HS.induction_on
      · rename_i y x
        exact ⟨j.symm x ⊗₂ₜ[𝕜] y, by simp⟩
      · rename_i hs ht
        obtain ⟨S, rfl⟩ := hs
        obtain ⟨T, rfl⟩ := ht
        exact ⟨_, map_add _ S T⟩
      · exact (LinearIsometry.isometry _).isClosedEmbedding.isClosed_range)

variable {F}

set_option backward.isDefEq.respectTransparency.types false in
@[simp] lemma hs_tmul (x : X) (y : F) :
    hs j F (x ⊗₂ₜ[𝕜] y) = HS.rankOne 𝕜 y (j x) := by simp [hs]

end HTensor

namespace PTensor

private def tcL : X ⊗π[𝕜] F →L[𝕜] TC 𝕜 E F :=
  lift ((TC.rankOne 𝕜).flip.comp j.toLinearIsometry.toContinuousLinearMap)

omit [CompleteSpace E] in
private lemma tcL_tmul (x : X) (y : F) :
    tcL j F (x ⊗πₜ[𝕜] y) = TC.rankOne 𝕜 y (j x) := by simp [tcL]

omit [CompleteSpace E] in
private lemma tcL_bound : ‖tcL j F‖ ≤ 1 :=
  opNorm_le _ zero_le_one fun x y => by rw [tcL_tmul, TC.norm_rankOne]; simp [mul_comm]

private lemma tcL_surj (T : TC 𝕜 E F) :
    ∃ t, tcL j F t = T ∧ ‖t‖ ≤ ‖T‖ := by
  obtain ⟨I, x, y, hc, ht⟩ := T.exists_nuclear
  let f i := j.symm (x i) ⊗πₜ[𝕜] y i
  have h i : ‖f i‖ ≤ ‖y i‖ * ‖x i‖ :=
    (norm_tmul_le ..).trans (by simp [mul_comm])
  obtain ⟨t, hsum⟩ := hc.summable.of_norm_bounded h
  refine ⟨t, ((tcL j F).hasSum hsum).unique ?_, hsum.norm_le_of_bounded hc h⟩
  simpa only [f, tcL_tmul, LinearIsometryEquiv.apply_symm_apply]

private lemma toHS_tcL (t : X ⊗π[𝕜] F) :
    TC.toHS 𝕜 E F (tcL j F t) = HTensor.hs j F (toHilbert t) := by
  have : (TC.toHS 𝕜 E F).comp (tcL j F) =
      (HTensor.hs j F).toLinearIsometry.toContinuousLinearMap.comp toHilbert := by
    apply ext
    intro x y
    simp [tcL_tmul]
    ext
    simp
  exact DFunLike.congr_fun this t

variable [CompleteSpace X]

private lemma tcL_norm (t : X ⊗π[𝕜] F) : ‖tcL j F t‖ = ‖t‖ := by
  refine le_antisymm ?_ ?_
  · simpa using (tcL j F).le_of_opNorm_le (tcL_bound j F) t
  obtain ⟨s, he, hs⟩ := tcL_surj j F (tcL j F t)
  have e : s = t := by
    apply toHilbert_injective
    apply (HTensor.hs j F).injective
    rw [← toHS_tcL, ← toHS_tcL, he]
  rwa [e] at hs

/-- Projective tensor as trace class operators. -/
def tc : X ⊗π[𝕜] F ≃ₗᵢ[𝕜] TC 𝕜 E F :=
  .ofSurjective ⟨(tcL j F).toLinearMap, tcL_norm j F⟩ fun T => by
    obtain ⟨t, he, -⟩ := tcL_surj j F T
    exact ⟨t, he⟩

variable {F}

@[simp] lemma tc_tmul (x : X) (y : F) :
    tc j F (x ⊗πₜ[𝕜] y) = TC.rankOne 𝕜 y (j x) :=
  tcL_tmul ..

lemma toHS_tc (t : X ⊗π[𝕜] F) :
    TC.toHS 𝕜 E F (tc j F t) = HTensor.hs j F (toHilbert t) :=
  toHS_tcL ..

end PTensor

end OAI.NumberTheory.Langlands
