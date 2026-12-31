module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.StageAward

/-!
# Lifting raw lists of tensors
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections ED HeckeLFunctions Align
open scoped InnerProductSpace PTensor
open Filter

variable [Division] [HaveHeightSpectrum]
variable {B : Base} [B.R.NeutralTensor] [B.Valid] {T : Tower B} [T.Valid]
variable {q : LieQuotient T.K} {r : ℝ} {t : Tape B.P r} {l : t.Label q.G}

attribute [local instance low] InnerProductSpace.complexToReal

variable {L M : T.Level}

@[expose] public section

def hoist (h : L ≤ M) : L.harmonic →ₗᵢ[ℂ] M.harmonic :=
  ⟨Submodule.inclusion (T.heightSpectrum.mono h),fun _ => rfl⟩

def hoistR (h : L ≤ M) : L.harmonic →ₗᵢ[ℝ] M.harmonic :=
  ⟨(hoist h).restrictScalars ℝ,fun _ => rfl⟩
abbrev loft (h : L ≤ M) := (hoistR h).toContinuousLinearMap

def upLoom (h : L ≤ M) : L.Loom →L[ℝ] M.Loom := PTensor.map (loft h) (loft h)

lemma norm_loft (h : L ≤ M) : ‖loft h‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    (fun x => ((hoist h).norm_map x).le.trans_eq (one_mul _).symm)

lemma norm_upLoom (h : L ≤ M) : ‖upLoom h‖ ≤ 1 :=
  (PTensor.norm_map_le ..).trans
    ((mul_le_mul (norm_loft h) (norm_loft h) (norm_nonneg (loft h)) zero_le_one).trans_eq (one_mul _))

lemma dist_upLoom (h : L ≤ M) (s t) : dist (upLoom h s) (upLoom h t) ≤ dist s t := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact (ContinuousLinearMap.le_of_opNorm_le _ (norm_upLoom h) _).trans_eq (one_mul _)

lemma clean_hoist {ι : Type} [Fintype ι] {u v : ι → L.harmonic}
    {a b : ι → ℝ} {τ : L.Loom} {t : M.Loom} (h : L ≤ M) {δ ε : ℝ}
    (raw : blot u v a b + dist (spread u v) τ ≤ δ)
    {z : M.Z} (slip : ∀ x ∈ ({1,z} : Set _),
      √x.scale * (δ + dist (upLoom h τ) t) ≤ ε) :
    Clean M.harmonic (hoist h ∘ u) (hoist h ∘ v) a b z t ε := by
  have e : spread (hoist h ∘ u) (hoist h ∘ v) = upLoom h (spread u v) := by
    simp only [spread, upLoom,map_sum,map_nsmul,PTensor.map_tmul]
    rfl
  intro x hx
  rw [e]
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)) (slip x hx)
  change blot u v a b + _ ≤ _
  linarith only [raw, dist_triangle (upLoom h (spread u v)) (upLoom h τ) t,
    dist_upLoom h (spread u v) τ]

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
