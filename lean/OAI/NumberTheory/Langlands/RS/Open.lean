module

public import OAI.NumberTheory.Langlands.RS.Fold
import OAI.NumberTheory.Langlands.MGL.ThetaLemmas
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.Parabolic
import OAI.MeasureTheory.Langlands.HaarSquareUnfolding
import OAI.NumberTheory.Langlands.AdelicHeight
import OAI.NumberTheory.Langlands.FastGL

/-!
# Unfold the strong-seed series

Use absolute estimates from `Fold` and the Haar square through
`unip` and rational points, picking up a Whittaker coefficient.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open Analysis.Langlands GroupTheory.Langlands MeasureTheory.Langlands

open _root_.MeasureTheory Filter Topology MGL
open scoped FastGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
local notation "G" => MGL n (Adele F)
section

variable {ψ : AddCharacter (Adele F)} {f φ : MGL n (Adele F) → ℂ}
  (hf : StrongThetaSeed ψ f) (hφ : IsModerate φ)

local notation "N" => unip n (Adele F)
local notation "D" => unip n F

private lemma nu_unip (s : ℂ) (u : N) : nu s u.val = 1 := by
  have h : detNorm u.val = 1 := by
    change uvol (MGL.det u.val) = 1
    rw [det_of_mem_unip u.prop, map_one]
  rw [nu_apply, h, Complex.ofReal_one, Complex.one_cpow]

private def row (f φ : G → ℂ) (s : ℂ) (g : G) :=
  f g * (φ g * nu s g)

include hf in
private lemma inner (s : ℂ) :
    (fun g => ∫ u : N, row f φ s (u.val * g) ∂(unipDHaar n F)) =
    (fun g => f g * whittakerCoeff ψ⁻¹ φ g * nu s g) := by
  funext g
  rw [whittakerCoeff, ← integral_const_mul, ← integral_mul_const]
  congr 1
  funext u
  rw [row, hf.whittaker u, map_mul, nu_unip, ψ.whit_inv, inv_inv, one_mul]
  ring

local notation "Q" => MGL n F ⧸ D

include hφ

private lemma rat_row (s : ℂ) (g : G) (γ : MGL n F) :
    row f φ s (rat γ * g) = f (rat γ * g) * (φ g * nu s g) := by
  rw [row, map_mul, nu_rat, one_mul, hφ.rat]

private lemma sum_row (s : ℂ) (g : G) :
    (∑' γ : Q, row f φ s (rat (leftOut γ) * g)) = nSeries f g * (φ g * nu s g) := by
  simp only [rat_row hφ, nSeries, tsum_mul_right]

private lemma sum_norm_row (s : ℂ) (g : G) :
    (∑' γ : Q, ‖row f φ s (rat (leftOut γ) * g)‖) = nSeriesAbs f g * ‖φ g * nu s g‖ := by
  simp only [rat_row hφ, norm_mul, nSeriesAbs, tsum_mul_right]

include hf
variable [NeZero n] [HasFiniteVolume]

lemma open_right (hψ : ψ.IsGlobal) :
    ∀ᶠ s in comap Complex.re atTop,
      LaplaceIntegrable (fold (nSeries f) φ) s ∧
      Integrable (fun g => f g * whittakerCoeff ψ⁻¹ φ g * nu s g) (unipAdelQ n F) ∧
      laplace (fold (nSeries f) φ) s =
        ∫ g, f g * whittakerCoeff ψ⁻¹ φ g * nu s g ∂(unipAdelQ n F) := by
  have : SFinite (sweep n F) := by unfold sweep; infer_instance
  let r : D →* N := (Blocks.ones n).unipotentRat F
  have hu : IsDQHaar rat (adelHaar n F) (sweep n F) := isDQHaar_centered_swap
  have cl : IsClosedEmbedding (N).subtype := isClosed_unip.isClosedEmbedding_subtypeVal
  have : SecondCountableTopology N := cl.isEmbedding.secondCountableTopology
  have hs : IsDQHaar r (unipHaar n (Adele.haar F)) (unipDHaar n F) :=
    isDQHaar_dQHaar (discreteEmbedding_rat_subgroup _ _ r (fun _ => rfl)) _
  have hv : IsQHaar (N).subtype (unipHaar n (Adele.haar F)) (adelHaar n F) (unipAdelQ n F) :=
    isQHaar_qHaar cl _ _
  filter_upwards [fold_right hf hφ] with s hs'
  obtain ⟨hi,hl,eq⟩ := hs'
  refine ⟨hl, ?_⟩
  rw [← inner hf s, eq]
  simp only [← sum_row hφ (f := f)]
  refine unfold_square (discreteEmbedding_rat n F) (D).subtype_injective cl.continuous.measurable
    rfl hu hv hs (D).range_subtype ?_ ?_ ?_ ?_
  · exact (hf.continuous.mul (hφ.continuous.mul (continuous_nu s))).stronglyMeasurable
  · intro d g
    rw [rat_row hφ, Subgroup.coe_subtype, hf.rational hψ d]
    rfl
  · intro g
    simp only [rat_row hφ]
    exact ((hf.summable g).mul_right _).norm
  · simp only [sum_norm_row hφ]
    exact hi

end

lemma IsModerate.contra {φ : G → ℂ} (h : IsModerate φ) :
    IsModerate (φ ∘ contragredient) where
  continuous := h.continuous.comp continuous_contragredient
  rat γ g := by
    simp only [Function.comp_apply, map_mul, contragredient_rat, h.rat]
  bound := by
    obtain ⟨d,C,hC,hb⟩ := h.bound
    exact ⟨d,C,hC, fun g => by simpa [height_contragredient] using hb (contragredient g)⟩

theorem unfolding [HasFiniteVolume] [HaveTheta F] : HaveUnfolding F where
  moderate_contra := IsModerate.contra
  unfold_theta {n} hn {ψ} hψ {W φ} hw {Φ} hc hr hφ := by
    have : NeZero n := ⟨hn.ne'⟩
    have h := HaveTheta.equal hn hw hc hr
    refine ⟨(fiber_int h hφ).2, ?_⟩
    filter_upwards [open_right h hφ hψ] with s hs
    have eq : ieqFn W (whittakerCoeff ψ⁻¹ φ) Φ s =
        (fun g => W g * Φ (lastRow g) * whittakerCoeff ψ⁻¹ φ g * nu s g) := by
      funext g
      rw [ieqFn, mul_right_comm (W g)]
    rw [ieq, eq]
    exact hs

end OAI.NumberTheory.Langlands.RS
