module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Shade
public import OAI.NumberTheory.RankCircuits.LT.Arch.Iwasawa
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# The Abel transform
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {𝕜 : Type} [RCLike 𝕜]

@[fun_prop]
lemma continuous_tri_comp {X : Type*} [TopologicalSpace X]
    {z t : X → ℝ} {u : X → 𝕜} (hz : Continuous z) (ht : Continuous t) (hu : Continuous u) :
    Continuous fun x ↦ tri (z x) (t x) (u x) := by
  unfold tri
  exact ((continuous_scalar.comp (ray_continuous.comp (hz.sub (ht.div_const _)))).mul
    (continuous_diagA.comp (ray_continuous.comp ht))).mul (continuous_upper.comp hu)

lemma closed_tri (z t : ℝ) : IsClosedEmbedding (tri z t (𝕜 := 𝕜)) :=
  Function.LeftInverse.isClosedEmbedding
    (fun u ↦ congrArg Prod.snd (coords_tri z t u))
    continuous_coords.snd (by fun_prop)

variable [MeasureSpace 𝕜] [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

lemma pair_neg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    {f : 𝕜 → F} (hf : Integrable f) :
    (∫ u, f u) = ∫ u, (2:ℂ)⁻¹ • (f u + f (-u)) := by
  rw [integral_smul, integral_add hf hf.comp_neg, integral_neg_eq_self,
    ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

lemma ray_change (x : ℝ) (f : 𝕜 → ℂ) :
    (∫ u, f u) = (Real.exp x : ℂ) * ∫ u, f ((ray 𝕜 x : 𝕜) * u) := by
  simp only [val_ray, ← Algebra.smul_def]
  rw [Measure.integral_comp_smul_of_nonneg _ _ _ (hR := (Real.exp_pos _).le),
    ← Real.exp_nat_mul, ← dim, mul_div_cancel₀ _ (dim_pos 𝕜).ne',
    Complex.real_smul, Complex.ofReal_inv]
  field_simp

/-- The shared Abel weight in the noncentral parameter. -/
def braid (h : Knob) (t : ℝ) : ℂ := (h.curve t : ℂ) * Real.exp (-(t/2))

namespace Shade

variable (s : Shade 𝕜) (h : Knob)

lemma tri_integral (z t : ℝ) :
    (∫ u, s.kernel h (tri z t u)) = (h.curve z : ℂ) * braid h t := by
  have hint : Integrable (fun u ↦ s.kernel h (tri z t u)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      ((s.kernel_compact h).comp_isClosedEmbedding (closed_tri z t))
  rw [pair_neg hint, ray_change (-(t/2)), braid, ← s.abel h t, shell,
    Complex.ofReal_mul, ← integral_complex_ofReal, ← integral_const_mul]
  simp only [← integral_mul_const, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u ↦ ?_)
  let x := (ray 𝕜 (-(t/2)) : 𝕜) * u
  have e : radial (tri z t (-x)) = radial (tri z t x) := by simp [radial_tri]
  simp only [kernel, recipe, depth_tri]
  rw [e, radial_tri_ray,
    smul_eq_mul, ← s.pair z t x]
  ring

variable [Components 𝕜]

/-- Evaluation in Iwasawa coordinates, before constructing amplitudes. -/
def showAt (f : GL2 𝕜 → ℂ) : ℂ :=
  ∫ k : rots 𝕜, ∫ z, ∫ t, ∫ u,
    s.kernel h (tri z t u * (k:GL2 𝕜)⁻¹) * f (tri z t u * (k:GL2 𝕜)⁻¹)
    ∂volume ∂volume ∂volume ∂kVol

/-- Apply Abel transform when the test agrees with a separated profile. -/
lemma abel_test {f : GL2 𝕜 → ℂ} (p : rots 𝕜 → ℝ → ℝ → ℂ)
    (hp : ∀ (k : rots 𝕜) z t u, s.χ k * f (tri z t u * (k:GL2 𝕜)⁻¹) = p k z t) :
    s.showAt h f =
      ∫ k, ∫ z, (h.curve z : ℂ) * ∫ t, braid h t * p k z t
      ∂volume ∂volume ∂kVol := by
  unfold showAt
  refine integral_congr_ae (.of_forall fun k ↦ integral_congr_ae (.of_forall fun z ↦ ?_))
  dsimp only
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only
  rw [← mul_assoc, ← s.tri_integral, ← integral_mul_const]
  exact integral_congr_ae (.of_forall fun u ↦ by dsimp only; rw [s.kernel_right, ← hp k z t u]; ring)

lemma abel_line {f : GL2 𝕜 → ℂ} (p : ℝ → ℝ → ℂ)
    (hp : ∀ (k : rots 𝕜) z t u, f (tri z t u * (k:GL2 𝕜)) = p z t * s.χ k) :
    s.showAt h f = ∫ z, (h.curve z : ℂ) * ∫ t, braid h t * p z t := by
  rw [s.abel_test h (fun _ ↦ p), integral_const]
  · simp
  intro k z t u
  change s.χ k * f (_ * (k⁻¹ : rots 𝕜).val) = _
  rw [hp, s.χ_inv]
  have := s.χ_ne k
  field_simp

lemma show_fixed {f : GL2 𝕜 → ℂ} (c : ℂ)
    (hp : ∀ (k : rots 𝕜) z t u,
      f (tri z t u * (k:GL2 𝕜)) = (Real.exp (t/2) : ℂ) * c * s.χ k) :
    s.showAt h f = c := by
  rw [s.abel_line h (fun _ t ↦ (Real.exp (t/2) : ℂ) * c) hp]
  have e (t : ℝ) : braid h t * ((Real.exp (t/2) : ℂ) * c) = (h.curve t : ℂ) * c := by
    rw [braid, Real.exp_neg, Complex.ofReal_inv]
    have : (Real.exp (t/2) : ℂ) ≠ 0 := by simp
    field_simp
  simp only [e, integral_mul_const, integral_complex_ofReal, h.curve_one, Complex.ofReal_one,
    one_mul]

end Shade

def Shifted (h' h : Knob) (x : ℝ) : Prop :=
  ∀ t, h'.curve t = (h.curve (t+x) + h.curve (t-x)) / 2

def fee (x : ℝ) : ℂ := Real.exp (-(x/2))

lemma fee_zero : fee 0 = 1 := by simp [fee]

lemma fee_add (x y : ℝ) : fee (x+y) = fee x * fee y := by
  simp [fee, add_div, Real.exp_add, mul_comm]

lemma Shifted.curve {h' h : Knob} {x : ℝ} (sh : Shifted h' h x) {p : ℝ → ℂ}
    (hp : Continuous p) :
    (∫ t, (h'.curve t : ℂ) * p t) =
      ∫ t, (h.curve t : ℂ) * ((p (x+t) + p (-x+t)) / 2) := by
  let f (y t : ℝ) := (h.curve t : ℂ) * p (y+t)
  have i (y) : Integrable (f y) :=
    ((Complex.continuous_ofReal.comp h.curve_smooth.continuous).mul
      (hp.comp (continuous_const.add continuous_id))).integrable_of_hasCompactSupport
        (h.curve_compact.comp_left Complex.ofReal_zero).mul_right
  calc
    _ = ∫ t, (f x (t + -x) + f (-x) (t+x)) / 2 := by
      refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [f]
      rw [show x+(t + -x)=t by ring, show -x+(t+x)=t by ring, sh t, sub_eq_add_neg]
      push_cast; ring
    _ = ∫ t, (f x t + f (-x) t) / 2 := by
      rw [integral_div, integral_add ((i _).comp_add_right _) ((i _).comp_add_right _),
        integral_add_right_eq_self, integral_add_right_eq_self, integral_div,
        integral_add (i _) (i _)]
    _ = _ := integral_congr_ae (.of_forall fun t ↦ by dsimp only [f]; ring)

namespace Shade

variable [Components 𝕜]

lemma parabolic (s : Shade 𝕜) (h : Knob) {f : GL2 𝕜 → ℂ}
    (p : rots 𝕜 → ℝ → ℂ)
    (hp : ∀ (k : rots 𝕜) z t u, f (tri z t u * (k:GL2 𝕜)⁻¹) = p k t) :
    s.showAt h f = ∫ k, ∫ t, (h.curve t : ℂ) * (fee t * (s.χ k * p k t)) ∂volume ∂kVol := by
  rw [s.abel_test h (fun k _ t ↦ s.χ k * p k t) (fun k z t u ↦ by rw [hp])]
  simp only [braid, fee, mul_assoc, integral_mul_const,
    integral_complex_ofReal, h.curve_one, Complex.ofReal_one, one_mul]

lemma show_shift (s : Shade 𝕜) {h' h : Knob} {x : ℝ} (sh : Shifted h' h x)
    {f : GL2 𝕜 → ℂ} (hf : Continuous f)
    (hp : ∀ g z t u, f (tri z t u * g) = f (tri 0 t 0 * g)) :
    s.showAt h' f = s.showAt h (fun g ↦
      (fee x * f (diagA (ray 𝕜 x) * g) + fee (-x) * f (diagA (ray 𝕜 (-x)) * g)) / 2) := by
  let p (k : rots 𝕜) (t : ℝ) := f (tri 0 t 0 * (k:GL2 𝕜)⁻¹)
  rw [s.parabolic h' p (fun k z t u ↦ hp _ z t u),
    s.parabolic h (fun k t ↦ (fee x * p k (x+t) + fee (-x) * p k (-x+t)) / 2)]
  · refine integral_congr_ae (.of_forall fun k ↦ ?_)
    dsimp only
    rw [sh.curve (p := fun t ↦ fee t * (s.χ k * p k t)) (by unfold fee p; fun_prop)]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only
    rw [fee_add, fee_add]; ring
  · intro k z t u
    simp only [← mul_assoc, diagA_mul_tri]
    rw [hp, hp _ (z + -x/2)]

end Shade
end Arch
end OAI.NumberTheory.RankCircuits.LT
