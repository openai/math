module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Fullness
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Intertwine

/-!
# Stable-height equivalence
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ED Forms TimeGroup

section

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] (L : T.Level) [L.CoreScores]

def unStable : L.St →L[ℂ] L.height := L.toSt.adjoint

class StableHeight : Prop where
  surj : Function.Surjective L.toSt

variable [L.HasToSt]

lemma stLeft_toSt [L.Stable] (z : L.Z) (x : L.height) :
    L.stLeft z (L.toSt x) = L.toSt (L.heightRep.ρ z x) := by
  rw [stLeft_apply]
  erw [L.stPull_toSt]
  rw [hPull, map_smul, inv_inv, smul_smul, scale_inv, Real.sqrt_inv, Complex.ofReal_inv,
    mul_inv_cancel₀, one_smul]
  exact_mod_cast (Real.sqrt_pos_of_pos (scale_pos z)).ne'

lemma unStable_toSt (x : L.height) : L.unStable (L.toSt x) = x := by
  apply ext_inner_left ℂ
  intro y
  rw [unStable, ContinuousLinearMap.adjoint_inner_right]
  exact L.toSt_inner ..

section
variable [L.StableHeight]

lemma toSt_unStable (x : L.St) : L.toSt (L.unStable x) = x := by
  obtain ⟨y, rfl⟩ := StableHeight.surj x
  rw [unStable_toSt]

lemma norm_unStable (x : L.St) : ‖L.unStable x‖ = ‖x‖ := by
  rw [← L.norm_toSt, L.toSt_unStable]

def stableEquiv : L.St ≃ₗᵢ[ℂ] L.height where
  toLinearMap := L.unStable.toLinearMap
  invFun := L.toSt
  left_inv := L.toSt_unStable
  right_inv := L.unStable_toSt
  norm_map' := L.norm_unStable

lemma unStable_pull [L.Stable] (z : L.Z) (x : L.St) :
    L.unStable (L.stPull z x) = L.hPull z (L.unStable x) := by
  apply L.toSt_injective
  rw [← L.stPull_toSt, L.toSt_unStable, L.toSt_unStable]

end

variable {L} {M : T.Level} [M.CoreScores] [M.HasToSt] [T.CoherentSt]

lemma stIncl_toSt (h : L ≤ M) (g : L.height ≤ M.height) (x : L.height) :
    stIncl h (L.toSt x) = M.toSt (Submodule.inclusion g x) := by
  let i : L.height →ₗᵢ[ℂ] M.height := ⟨Submodule.inclusion g, fun _ => rfl⟩
  refine closure_minimal ?_
    (isClosed_eq ((stIncl h).continuous.comp L.toSt.continuous)
      (M.toSt.continuous.comp i.continuous))
    (L.dense_echo x)
  rintro v ⟨X, C, ρ, p, hv⟩
  have hr : (M.wires.meter X).Rational ρ :=
    fun a => CoherentSt.wire_mono h (hv.sees.rat a)
  have he := L.sees_of M hv.sees hr
  change stIncl h (L.toSt v) = M.toSt (Submodule.inclusion g v)
  rw [L.sees_toSt hv.sees, M.sees_toSt (show M.engine.Sees B.heightScalar
    (Submodule.inclusion g v) ρ p from he)]
  exact stIncl_vWire h hv.sees.pos hv.sees.rat p

lemma unStable_stIncl [L.StableHeight] (h : L ≤ M) (g : L.height ≤ M.height)
    (x : L.St) :
    M.unStable (stIncl h x) = Submodule.inclusion g (L.unStable x) := by
  obtain ⟨y, rfl⟩ := StableHeight.surj x
  rw [stIncl_toSt h g, M.unStable_toSt, L.unStable_toSt]

end

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open ED Forms Level

variable [Division] {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [Algebra K0 B.k] [Points B.k] [Points.FramesAPI B.k]
variable [SecondCountableTopology T.K] [T.CoherentSt]
  [∀ L : T.Level, L.CoreScores] [∀ L : T.Level, L.HasToSt]
  [∀ L : T.Level, L.Stable]

theorem stableHeight_of_fullness (h : T.Fullness) (hc : T.CoherentHeight)
    (hi : ∀ q : LieQuotient T.K,
      ∃ i : (T.motion q).height B.heightScalar false →ₗᵢ[ℂ] (lie q).height,
        ∀ z x, (lie q).heightRep.ρ z (i x) =
          i (((T.motion q).heightRep B.heightScalar false).ρ z x)) :
    ∀ L : T.Level, L.StableHeight := by
  have onto (q : LieQuotient T.K) : Function.Surjective (lie q).toSt := by
    obtain ⟨i, hi⟩ := hi q
    intro y
    obtain ⟨x, rfl⟩ := h.lie q ((lie q).toStIso.comp i) (fun z x =>
      ((lie q).stLeft_toSt z (i x)).trans (congrArg (lie q).toSt (hi z x))) y
    exact ⟨i x, rfl⟩
  intro L
  cases L with
  | lie q => exact ⟨onto q⟩
  | full =>
    refine ⟨fun y => ?_⟩
    have hc' : IsClosed (Set.range (full : T.Level).toSt) :=
      (full : T.Level).toStIso.isometry.isClosedEmbedding.isClosed_range
    refine closure_minimal ?_ hc' (h.dense y)
    rintro _ ⟨q, w, rfl⟩
    obtain ⟨x, rfl⟩ := onto q w
    exact ⟨_, (stIncl_toSt (le_full _) (hc.mono (le_full _)) x).symm⟩
