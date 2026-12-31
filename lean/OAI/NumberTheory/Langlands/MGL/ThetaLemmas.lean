module

public import OAI.NumberTheory.Langlands.MGL.ThetaAPI
import OAI.NumberTheory.Langlands.ParabolicMap

/-! # Convergence and invariance of theta series -/

public section

open Filter Topology

namespace OAI.NumberTheory.Langlands.MGL

open GroupTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)
local notation "Γ" => (MGL n F ⧸ unip n F)

variable {ψ : AddCharacter (Adele F)} {f : MGL n (Adele F) → ℂ}

lemma NCompactBound.summable (hf : NCompactBound f) (g : G) :
    Summable (fun γ : Γ => f (rat (leftOut γ) * g)) := by
  obtain ⟨b, hb, h⟩ := hf {g} isCompact_singleton
  exact hb.of_norm_bounded (fun γ => h γ g rfl)

lemma NCompactBound.norm_le (hf : NCompactBound f) (g : G) :
    ‖nSeries f g‖ ≤ nSeriesAbs f g :=
  norm_tsum_le_tsum_norm (hf.summable g).norm

lemma nSeriesAbs_nonneg (f : G → ℂ) (g : G) : 0 ≤ nSeriesAbs f g :=
  tsum_nonneg fun _ => norm_nonneg _

lemma NCompactBound.of_le (hf : NCompactBound f) {f' : G → ℂ}
    (h : ∀ g, ‖f' g‖ ≤ ‖f g‖) : NCompactBound f' := by
  intro S hS
  obtain ⟨b, hb, hb'⟩ := hf S hS
  exact ⟨b, hb, fun γ g hg => (h _).trans (hb' γ g hg)⟩

lemma NCompactBound.nSeriesAbs_le (hf : NCompactBound f) {f' : G → ℂ}
    (h : ∀ g, ‖f' g‖ ≤ ‖f g‖) (g : G) : nSeriesAbs f' g ≤ nSeriesAbs f g :=
  ((hf.of_le h).summable g).norm.tsum_le_tsum (fun _ => h _) (hf.summable g).norm

lemma NCompactBound.continuous_nSeries (hf : NCompactBound f) (hc : Continuous f) :
    Continuous (nSeries f) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨S, hS, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨b, hb, h⟩ := hf S hS
  exact (continuousOn_tsum (fun _ => (hc.comp (continuous_const.mul continuous_id)).continuousOn)
    hb h).continuousAt hg

lemma NCompactBound.continuous_nSeriesAbs (hf : NCompactBound f) (hc : Continuous f) :
    Continuous (nSeriesAbs f) := by
  refine continuous_iff_continuousAt.mpr fun g => ?_
  obtain ⟨S, hS, hg⟩ := exists_compact_mem_nhds g
  obtain ⟨b, hb, h⟩ := hf S hS
  suffices ContinuousOn (nSeriesAbs f) S from this.continuousAt hg
  unfold nSeriesAbs
  refine continuousOn_tsum (fun _ => ?_) hb (fun γ g hg => ?_)
  · exact (hc.comp (continuous_const.mul continuous_id)).norm.continuousOn
  · rw [norm_norm]
    exact h γ g hg

lemma whittaker_rational (hψ : ψ.IsGlobal) (hf : ψ.IsWhittaker f)
    (u : unip n F) (g : G) : f (rat u.val * g) = f g := by
  change f (map (algebraMap F (Adele F)) u.val * g) = _
  rw [hf.eq (map_mem_unip _ u.prop), simpleSum_map, hψ.2, Circle.coe_one, one_mul]

lemma leftMk_mul_right {A : Type*} [Group A] (H : Subgroup A) (x y : A) :
    leftMk H (x * y) = y⁻¹ • leftMk H x := by
  unfold leftMk
  rw [mul_inv_rev]
  rfl

lemma rat_leftOut_mul (hf : ∀ (u : unip n F) g, f (rat u.val * g) = f g)
    (δ : MGL n F) (γ : Γ) (g : G) :
    f (rat (leftOut γ) * (rat δ * g)) = f (rat (leftOut (δ⁻¹ • γ)) * g) := by
  rw [← mul_assoc, ← map_mul,
    show δ⁻¹ • γ = leftMk (unip n F) (leftOut γ * δ) by simp [leftMk_mul_right]]
  symm
  refine leftOut_leftMk (fun x => f (rat x * g)) (fun u y => ?_) _
  rw [map_mul, mul_assoc, hf]

lemma nSeries_rational (hf : ∀ (u : unip n F) g, f (rat u.val * g) = f g)
    (δ : MGL n F) (g : G) : nSeries f (rat δ * g) = nSeries f g := by
  simp_rw [nSeries, rat_leftOut_mul hf δ]
  exact (MulAction.toPerm δ⁻¹).tsum_eq (fun γ : Γ => f (rat (leftOut γ) * g))

lemma nSeriesAbs_rational (hf : ∀ (u : unip n F) g, f (rat u.val * g) = f g)
    (δ : MGL n F) (g : G) : nSeriesAbs f (rat δ * g) = nSeriesAbs f g := by
  simp_rw [nSeriesAbs, rat_leftOut_mul hf δ]
  exact (MulAction.toPerm δ⁻¹).tsum_eq (fun γ : Γ => ‖f (rat (leftOut γ) * g)‖)

namespace StrongThetaSeed

lemma summable (hf : StrongThetaSeed ψ f) (g : G) :
    Summable (fun γ : Γ => f (rat (leftOut γ) * g)) :=
  hf.compact.summable g

lemma continuous_nSeries (hf : StrongThetaSeed ψ f) : Continuous (nSeries f) :=
  hf.compact.continuous_nSeries hf.continuous

lemma continuous_nSeriesAbs (hf : StrongThetaSeed ψ f) : Continuous (nSeriesAbs f) :=
  hf.compact.continuous_nSeriesAbs hf.continuous

lemma rational (hf : StrongThetaSeed ψ f) (hψ : ψ.IsGlobal) (u : unip n F) (g : G) :
    f (rat u.val * g) = f g :=
  whittaker_rational hψ hf.whittaker u g

lemma nSeries_rat (hf : StrongThetaSeed ψ f) (hψ : ψ.IsGlobal) (δ : MGL n F) (g : G) :
    nSeries f (rat δ * g) = nSeries f g :=
  nSeries_rational (hf.rational hψ) δ g

lemma nSeriesAbs_rat (hf : StrongThetaSeed ψ f) (hψ : ψ.IsGlobal) (δ : MGL n F) (g : G) :
    nSeriesAbs f (rat δ * g) = nSeriesAbs f g :=
  nSeriesAbs_rational (hf.rational hψ) δ g

end StrongThetaSeed

end OAI.NumberTheory.Langlands.MGL
