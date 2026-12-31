module

public import OAI.NumberTheory.Langlands.RS.Open
public import OAI.NumberTheory.Langlands.RS.IntegralFE
import OAI.NumberTheory.Langlands.RS.Poisson.LaplaceFE
import OAI.NumberTheory.Langlands.MGL.QuotBasic
import OAI.NumberTheory.Langlands.MGL.ThetaLemmas
import OAI.NumberTheory.Langlands.AdelicRational
import OAI.NumberTheory.Langlands.FastGL
import OAI.Analysis.Langlands.FourierBasic

/-!
# Balanced global FE from reflection of theta series

We first fold a theta series and its mirror along centered automorphic
quotients. The seed mirror relation may have two exponential error
terms sharing the same "period" function on the centered quotient;
thus the *difference* integrates explicitly without assumptions on
integrability of that period. The resulting reflection relation on
folded functions feeds directly into the Laplace continuation.

The seed mirror here is a statement about the summed series, obtained
via mirabolic expansion (and in equal ranks, Poisson for the rows).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open _root_.MeasureTheory Filter Topology MGL

namespace Mirror

open Analysis.Langlands

open Complex
open scoped FastGL

variable {n : ℕ} {F : Type} [Field F] [NumberField F]
local notation "G" => MGL n (Adele F)

def twist : Balanced → ℂ
  | .equal => 0
  | .adj => -(1/2)

def seed (b : Balanced) (W : MGL (b.rank n) (Adele F) → ℂ)
    (Φ : (Fin n → Adele F) → ℂ) : G → ℂ :=
  match b with
  | .equal => fun g => W g * Φ (lastRow g)
  | .adj => fun g => W (embedUL (Nat.le_succ n) g)

def Reflects (b : Balanced) (c : ℂ) (f f' p : G → ℂ) (x y : ℂ) : Prop :=
  ∀ (t : ℝ) (g : G),
    exp (twist b * t) * nSeries f (fiber t g) -
      exp (-t) * exp (twist b * -t) * nSeries f' (contragredient (fiber t g)) =
    exp (c * t) * (exp (-t) * y - x) * p g

private def sh (b : Balanced) (f φ : G → ℂ) (t : ℝ) :=
  exp (twist b * t) • fold (nSeries f) φ t

variable {ψ : AddCharacter (Adele F)} {f f' φ p : MGL n (Adele F) → ℂ}
  {b : Balanced} {W : MGL (b.rank n) (Adele F) → ℂ} {Φ Φ' : (Fin n → Adele F) → ℂ}
  {c d : ℂ}
  (hψ : ψ.IsGlobal) (hf : StrongThetaSeed ψ f) (hf' : StrongThetaSeed ψ⁻¹ f')
  (hφ : IsModerate φ)

private lemma bFn_eq (V : G → ℂ) (s : ℂ) :
    bFn b W V Φ s = fun g => seed b W Φ g * V g * nu (s + twist b) g := by
  cases b
  · funext g
    simp only [bFn, ieqFn, seed, twist, add_zero]
    ring
  · simp only [bFn, seed, twist, ← sub_eq_add_neg]
    rfl

variable [NeZero n] [HasFiniteVolume]

include hψ hφ in
private lemma right (hw : StrongThetaSeed ψ (seed b W Φ)) :
    Poisson.Far (sh b (seed b W Φ) φ) ∧
    ∀ I : Mer, (∀ᶠ s in comap re atTop, I ∈ Mer.Reg s ∧
      I s = laplace (sh b (seed b W Φ) φ) s) →
    IsIntegral b (unipAdelQ n F) W (whittakerCoeff ψ⁻¹ φ) Φ I := by
  have tend : Tendsto (· + twist b) (comap re atTop) (comap re atTop) :=
    tendsto_comap_iff.mpr <| tendsto_atTop_add_const_right _ _ tendsto_comap
  have ev := tend.eventually (open_right hw hφ hψ)
  constructor
  · filter_upwards [ev] with s hs
    exact laplaceIntegrable_exp_smul.mpr hs.1
  · intro I h
    filter_upwards [ev,h] with s hs hI
    rw [bIntegral, bFn_eq]
    exact ⟨hs.2.1, hI.1, hI.2.trans ((laplace_exp_smul ..).trans hs.2.2)⟩

omit [HasFiniteVolume] [NeZero n] in
private lemma contra_fiber (t : ℝ) (g : G) :
    fiber (-t) (contragredient g) = contragredient (fiber t g) := by
  have det : detNorm (contragredient g) = (detNorm g)⁻¹ := by
    change uvol (MGL.det (contragredient g)) = (uvol (MGL.det g))⁻¹
    rw [det_contragredient]
    apply eq_inv_of_mul_eq_one_left
    rw [← map_mul, inv_mul_cancel, map_one]
  have log : logDet (contragredient g) = (logDet g)⁻¹ := by
    rw [logDet_apply, det, Real.log_inv, logDet_apply]
    rfl
  simp only [fiber, centered_apply, map_mul, contragredient_split, log]
  rfl

private def rf (f' φ : G → ℂ) (t : ℝ) (g : G) :=
  nSeries f' (contragredient (fiber t g)) * φ (fiber t g)

include hψ hf' hφ

private lemma reflected (t : ℝ) :
    Integrable (rf f' φ t) (autoMeasure n F) ∧
    fold (nSeries f') (φ ∘ contragredient) (-t) =
      ∫ g, rf f' φ t g ∂(autoMeasure n F) := by
  let k := fun g : G =>
    nSeries f' (fiber (-t) g) * (φ ∘ contragredient) (fiber (-t) g)
  have fc : Continuous (fiber (-t) : G → G) := by
    unfold fiber
    fun_prop
  have cont : Continuous k :=
    (hf'.continuous_nSeries.mul hφ.contra.continuous).comp fc
  have rat_k γ g : k (rat γ * g) = k g := by
    have e : fiber (-t) (rat γ * g) = rat γ * fiber (-t) g := by
      rw [fiber, fiber, map_mul, centered_rat, ← mul_assoc, (split_commute ..).eq, mul_assoc]
    dsimp only [k]
    rw [e, hf'.nSeries_rat hψ.inv, hφ.contra.rat]
  have split_k s g : k (split n F s * g) = k g := by
    simp only [k, fiber, map_mul, centered_split, one_mul]
  have h := autoMeasure_contragredient cont.stronglyMeasurable rat_k split_k
  have eq : rf f' φ t = fun g => k (contragredient g) := by
    funext g
    simp only [rf, k, Function.comp_apply, contra_fiber, contragredient_contragredient]
  rw [eq]
  exact ⟨h.integrable_iff.mpr ((fiber_int hf' hφ.contra).1 _), h.integral_eq.symm⟩

include hf in
private lemma symmetry {x y} (h : Reflects b c f f' p x y) (he : SplitEigen d φ) :
    let P := ∫ g, p g * φ (centered g) ∂(autoMeasure n F)
    Poisson.Symmetry (sh b f φ) (sh b f' (φ ∘ contragredient)) (c + d) (x * P) (y * P) := by
  intro P t
  obtain ⟨i, eq⟩ := reflected hψ hf' hφ t
  have e :
      sh b f φ t - exp (-t) * sh b f' (φ ∘ contragredient) (-t) =
      exp ((c+d)*t) * (exp (-t) * y - x) * P := by
    dsimp only [sh, smul_eq_mul, P]
    rw [eq, ofReal_neg, ← mul_assoc, fold,
        ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
    simp only [← fiber.eq_1]
    rw [← integral_sub (((fiber_int hf hφ).1 t).const_mul _) (i.const_mul _)]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    change exp _ * (nSeries f (fiber t g) * φ (fiber t g)) - _ = _
    rw [rf, ← mul_assoc, ← mul_assoc (_ * exp _) _ (φ _), ← sub_mul,
        h t g, add_mul, exp_add]
    have : φ (fiber t g) = exp (d * t) * φ (centered g) := he _ _
    rw [this]
    ring
  linear_combination e

omit hf'

theorem fe
    (hf : StrongThetaSeed ψ (seed b W Φ))
    (hf' : StrongThetaSeed ψ⁻¹ (seed b (tilde W) Φ'))
    (h : Reflects b c (seed b W Φ) (seed b (tilde W) Φ') p (Φ 0) (Φ' 0))
    (he : SplitEigen d φ)
    (ht : whittakerCoeff ψ⁻¹⁻¹ (φ ∘ contragredient) = tilde (whittakerCoeff ψ⁻¹ φ)) :
    ∃ I : Mer,
      IsFEPair b (unipAdelQ n F) W (whittakerCoeff ψ⁻¹ φ) Φ Φ' 1 I ∧
      (∀ s, -1 ≤ meromorphicOrderAt I s) ∧
      ∀ s, I ∉ Mer.Reg s ↔
        (∫ g, p g * φ (centered g) ∂(autoMeasure n F)) ≠ 0 ∧
        ((s = -(c+d) ∧ Φ 0 ≠ 0) ∨ (s = 1-(c+d) ∧ Φ' 0 ≠ 0)) := by
  obtain ⟨far,right⟩ := Mirror.right hψ hφ hf
  obtain ⟨far',left⟩ := Mirror.right hψ.inv hφ.contra hf'
  obtain ⟨I,hi,hi',ho,poles⟩ := Poisson.continuation far far' (symmetry hψ hf hf' hφ h he)
  refine ⟨I, ⟨right _ hi, ?_⟩, ho, fun s => ?_⟩
  · rw [← ht, one_mul]
    exact left _ hi'
  · rw [poles]
    simp only [mul_ne_zero_iff]
    tauto

end Mirror

end OAI.NumberTheory.Langlands.RS
