module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OAI.NumberTheory.Transcendence.Shared.Laplacian
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Mathlib.Analysis.Matrix.Order

/-!
# Harmonic metrics

Degenerate (even rectangular) version of the harmonic matrix metric PDE. We
give pointwise formulation in terms of connection matrices, and show stability
under tensor products and elementary linear operations.

Matrix norm instances use `Matrix.Norms.Elementwise` throughout.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.HarmonicMetric

open Laplacian Matrix Filter
open scoped Matrix.Norms.Elementwise Kronecker Topology

variable {𝕜 : Type*} [RCLike 𝕜] {m n p q : Type*}
  [Fintype m] [Fintype n] [Fintype p] [Fintype q]

structure Connection (P : ℂ → Matrix m n 𝕜) (A : ℂ → Matrix n n 𝕜) (z : ℂ) : Prop where
  contDiffAt : ContDiffAt ℝ 2 P z
  deriv (d : ℂ) : fderiv ℝ P z d = P z * A d
  lap : Δ P z = P z * (A 1 * A 1 + A Complex.I * A Complex.I)

def HarmonicAt (P : ℂ → Matrix m n 𝕜) (z : ℂ) : Prop := ∃ A, Connection P A z

variable {P : ℂ → Matrix m n 𝕜} {A : ℂ → Matrix n n 𝕜} {z : ℂ}

lemma Connection.harmonicAt (h : Connection P A z) : HarmonicAt P z := ⟨_, h⟩

lemma HarmonicAt.contDiffAt (h : HarmonicAt P z) : ContDiffAt ℝ 2 P z :=
  h.choose_spec.contDiffAt

lemma Connection.differentiableAt (h : Connection P A z) : DifferentiableAt ℝ P z :=
  h.contDiffAt.differentiableAt (by simp)

open InnerProductSpace

lemma Connection.congr (h : Connection P A z)
    {Q : ℂ → Matrix m n 𝕜} (e : P =ᶠ[𝓝 z] Q) : Connection Q A z where
  contDiffAt := h.contDiffAt.congr_of_eventuallyEq e.symm
  deriv d := by rw [← e.fderiv_eq, h.deriv, e.eq_of_nhds]
  lap := by rw [← (laplacian_congr_nhds e).eq_of_nhds, h.lap, e.eq_of_nhds]

lemma HarmonicAt.congr (h : HarmonicAt P z)
    {Q : ℂ → Matrix m n 𝕜} (e : P =ᶠ[𝓝 z] Q) : HarmonicAt Q z :=
  (h.choose_spec.congr e).harmonicAt

lemma Connection.const {C : Matrix m n 𝕜} (h : ∀ d, C * A d = 0) :
    Connection (fun _ => C) A z where
  contDiffAt := contDiffAt_const
  deriv d := by simp [h d]
  lap := by simp [Matrix.mul_add, ← Matrix.mul_assoc, h]

lemma HarmonicAt.const {C : Matrix m n 𝕜} :
    HarmonicAt (fun _ => C) z :=
  ⟨fun _ => 0, .const (by simp)⟩

lemma Connection.add {Q : ℂ → Matrix m n 𝕜}
    (h : Connection P A z) (g : Connection Q A z) :
    Connection (fun x => P x + Q x) A z where
  contDiffAt := h.contDiffAt.add g.contDiffAt
  deriv d := by
    calc
      _ = fderiv ℝ P z d + fderiv ℝ Q z d := DFunLike.congr_fun
        (h.differentiableAt.hasFDerivAt.add g.differentiableAt.hasFDerivAt).fderiv d
      _ = _ := by rw [h.deriv, g.deriv, Matrix.add_mul]
  lap := by
    change Δ (P + Q) z = _
    rw [h.contDiffAt.laplacian_add g.contDiffAt, h.lap, g.lap, Matrix.add_mul]

lemma harmonicAt_iff_of_isUnit [DecidableEq n] {P : ℂ → Matrix n n 𝕜} (hz : IsUnit (P z)) :
    HarmonicAt P z ↔ ContDiffAt ℝ 2 P z ∧
      Δ P z = fderiv ℝ P z 1 * (P z)⁻¹ * fderiv ℝ P z 1 +
        fderiv ℝ P z Complex.I * (P z)⁻¹ * fderiv ℝ P z Complex.I := by
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hz
  constructor
  · rintro ⟨A, h⟩
    refine ⟨h.contDiffAt, ?_⟩
    simp only [h.lap, h.deriv, Matrix.mul_add, Matrix.mul_assoc,
      nonsing_inv_mul_cancel_left _ _ hdet]
  · rintro ⟨hc, hl⟩
    refine ⟨fun d => (P z)⁻¹ * fderiv ℝ P z d, hc, ?_, ?_⟩
    · intro d
      simp only [mul_nonsing_inv_cancel_left _ _ hdet]
    · simp only [hl, Matrix.mul_add, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hdet]

section map

variable {𝕜' : Type*} [RCLike 𝕜']

/-- Intertwine at the single point on zeroth and first metric jets. -/
lemma Connection.map (h : Connection P A z)
    (L : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜')
    (B : ℂ → Matrix q q 𝕜')
    (h₀ : ∀ d, L (P z * A d) = L (P z) * B d)
    (h₁ : ∀ d, L ((fderiv ℝ P z d) * A d) = L (fderiv ℝ P z d) * B d) :
    Connection (fun x => L (P x)) B z where
  contDiffAt := L.contDiff.contDiffAt.comp z h.contDiffAt
  deriv d := by
    calc
      _ = L (fderiv ℝ P z d) := DFunLike.congr_fun
        (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d
      _ = _ := by rw [h.deriv, h₀]
  lap := by
    calc
      _ = L (Δ P z) := h.contDiffAt.laplacian_CLM_comp_left
      _ = _ := by
        simp only [h.deriv] at h₁
        simp only [h.lap, Matrix.mul_add, map_add, ← Matrix.mul_assoc, h₁, h₀]

lemma Connection.map' (h : Connection P A z)
    (L : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜')
    (B : ℂ → Matrix q q 𝕜')
    (hL : ∀ d X, L (X * A d) = L X * B d) :
    Connection (fun x => L (P x)) B z :=
  h.map L B (fun _ => hL ..) (fun _ => hL ..)

end map

lemma Connection.repair (h : Connection P A z) (S : Matrix n n 𝕜)
    (hS : ∀ᶠ x in 𝓝 z, P x * S = 0) :
    Connection P (fun d => A d - S * A d) z := by
  let L : Matrix m n 𝕜 →L[ℝ] Matrix m n 𝕜 :=
    ((mulLinearMap ℝ).flip S).toContinuousLinearMap
  have hz : L ∘ P =ᶠ[𝓝 z] fun _ => 0 := hS
  have hd (d) : fderiv ℝ P z d * S = 0 := by
    calc
      _ = fderiv ℝ (L ∘ P) z d := (DFunLike.congr_fun
        (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d).symm
      _ = 0 := by rw [hz.fderiv_eq]; simp
  refine h.map (.id ℝ _) _ ?_ ?_ <;>
    simp [Matrix.mul_sub, ← Matrix.mul_assoc, hS.self_of_nhds, hd]

lemma Connection.add_repair (h : Connection P A z)
    (S : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (hS : ∀ᶠ x in 𝓝 z, P x * S = 0) (hC : C * S = C) :
    Connection (fun x => P x + C) (fun d => A d - S * A d) z :=
  (h.repair S hS).add (.const (by simp [Matrix.mul_sub, ← Matrix.mul_assoc, hC]))

lemma HarmonicAt.add_repair (h : HarmonicAt P z)
    (S : Matrix n n 𝕜) (C : Matrix m n 𝕜)
    (hS : ∀ᶠ x in 𝓝 z, P x * S = 0) (hC : C * S = C) :
    HarmonicAt (fun x => P x + C) z :=
  (h.choose_spec.add_repair S C hS hC).harmonicAt

lemma Connection.re {P : ℂ → Matrix m n ℂ} {A : ℂ → Matrix n n ℂ}
    (h : Connection P A z) (hP : ∀ᶠ x in 𝓝 z, ∀ i j, (P x i j).im = 0) :
    Connection (fun x => (P x).map Complex.re) (fun d => (A d).map Complex.re) z := by
  let L : Matrix m n ℂ →L[ℝ] Matrix m n ℝ :=
    Complex.imLm.mapMatrix.toContinuousLinearMap
  have he : L ∘ P =ᶠ[𝓝 z] fun _ => 0 := by
    filter_upwards [hP] with x hx using Matrix.ext fun i j => hx i j
  have hd (d i j) : (fderiv ℝ P z d i j).im = 0 := by
    change L (fderiv ℝ P z d) i j = 0
    have eq : L (fderiv ℝ P z d) = fderiv ℝ (L ∘ P) z d :=
      (DFunLike.congr_fun (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d).symm
    rw [eq, he.fderiv_eq]
    simp
  refine h.map Complex.reLm.mapMatrix.toContinuousLinearMap _ ?_ ?_
  all_goals
    intro d
    ext i j
    simp [Matrix.mul_apply, Complex.re_sum, hP.self_of_nhds, hd]

lemma HarmonicAt.re {P : ℂ → Matrix m n ℂ}
    (h : HarmonicAt P z) (hP : ∀ᶠ x in 𝓝 z, ∀ i j, (P x i j).im = 0) :
    HarmonicAt (fun x => (P x).map Complex.re) z :=
  (h.choose_spec.re hP).harmonicAt

/-! ## Divergence criterion -/

section

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

lemma fderiv_bilin {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (L : E →L[ℝ] F →L[ℝ] G) {f : H → E} {g : H → F} {z : H}
    (hf : DifferentiableAt ℝ f z) (hg : DifferentiableAt ℝ g z) (d : H) :
    fderiv ℝ (fun x => L (f x) (g x)) z d =
      L (f z) (fderiv ℝ g z d) + L (fderiv ℝ f z d) (g z) :=
  DFunLike.congr_fun ((L.hasFDerivAt.comp z hf.hasFDerivAt).clm_apply hg.hasFDerivAt).fderiv d

def clm₂ [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F →ₗ[ℝ] G) : E →L[ℝ] F →L[ℝ] G :=
  (LinearMap.toContinuousLinearMap.toLinearMap.comp L).toContinuousLinearMap

end

lemma fderiv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : E → Matrix m n 𝕜} {Q : E → Matrix n p 𝕜} {z : E}
    (hp : DifferentiableAt ℝ P z) (hq : DifferentiableAt ℝ Q z) (d : E) :
    fderiv ℝ (fun x => P x * Q x) z d =
      P z * fderiv ℝ Q z d + fderiv ℝ P z d * Q z :=
  fderiv_bilin (clm₂ (mulLinearMap ℝ (A := 𝕜) (l := m) (m := n) (n := p))) hp hq d

lemma lap_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℂ → E} (hf : ContDiffAt ℝ 2 f z) :
    Δ f z = fderiv ℝ (fun x => fderiv ℝ f x 1) z 1 +
      fderiv ℝ (fun x => fderiv ℝ f x Complex.I) z Complex.I := by
  have h := (hf.fderiv_right (m := 1) le_rfl).differentiableAt (by simp)
  have eq (d : ℂ) : fderiv ℝ (fun x => fderiv ℝ f x d) z d =
      fderiv ℝ (fderiv ℝ f) z d d :=
    DFunLike.congr_fun (((ContinuousLinearMap.apply ℝ E) d).hasFDerivAt.comp z
      h.hasFDerivAt).fderiv d
  rw [eq, eq, Lap.coord Complex.orthonormalBasisOneI, Fin.sum_univ_two]
  simp

lemma Connection.of_divergence {A : ℂ → ℂ → Matrix n n 𝕜}
    (hp : ContDiffAt ℝ 2 P z) (ha : ∀ d, DifferentiableAt ℝ (A d) z)
    (hd : ∀ᶠ x in 𝓝 z, ∀ d, fderiv ℝ P x d = P x * A d x)
    (hdiv : P z * (fderiv ℝ (A 1) z 1 + fderiv ℝ (A Complex.I) z Complex.I) = 0) :
    Connection P (fun d => A d z) z := by
  refine ⟨hp, hd.self_of_nhds, ?_⟩
  have eq (d : ℂ) : fderiv ℝ (fun x => fderiv ℝ P x d) z d =
      P z * fderiv ℝ (A d) z d + P z * (A d z * A d z) := by
    have he : (fun x => fderiv ℝ P x d) =ᶠ[𝓝 z] (fun x => P x * A d x) :=
      hd.mono fun x hx => hx d
    rw [he.fderiv_eq, fderiv_mul (hp.differentiableAt (by simp)) (ha d),
      hd.self_of_nhds, Matrix.mul_assoc]
  refine (lap_eq hp).trans ((congrArg₂ (· + ·) (eq 1) (eq Complex.I)).trans ?_)
  rw [add_add_add_comm, ← Matrix.mul_add, hdiv, zero_add, ← Matrix.mul_add]

/-! ## Tensor products -/

variable {Q : ℂ → Matrix p q 𝕜} {B : ℂ → Matrix q q 𝕜}

lemma Connection.bilin {r s : Type*} [Fintype r] [Fintype s]
    (hp : Connection P A z) (hq : Connection Q B z)
    (L : Matrix m n 𝕜 →L[ℝ] Matrix p q 𝕜 →L[ℝ] Matrix r s 𝕜)
    (D : ℂ → Matrix s s 𝕜)
    (hL : ∀ d X Y, L X Y * D d = L X (Y * B d) + L (X * A d) Y) :
    Connection (fun x => L (P x) (Q x)) D z where
  contDiffAt := L.isBoundedBilinearMap.contDiff.contDiffAt.comp z
    (hp.contDiffAt.prodMk hq.contDiffAt)
  deriv d := by
    calc
      _ = L (P z) (fderiv ℝ Q z d) + L (fderiv ℝ P z d) (Q z) :=
        fderiv_bilin L hp.differentiableAt hq.differentiableAt d
      _ = _ := by rw [hp.deriv, hq.deriv, hL]
  lap := by
    have he : Δ (fun x => L (P x) (Q x)) z =
        L (P z) (Δ Q z) + L (Δ P z) (Q z) +
          (2 : ℝ) • ∑ i, L (fderiv ℝ P z (Complex.orthonormalBasisOneI i))
            (fderiv ℝ Q z (Complex.orthonormalBasisOneI i)) :=
      Lap.bilin Complex.orthonormalBasisOneI L hp.contDiffAt hq.contDiffAt
    rw [he]
    simp [hp.lap, hq.lap, hp.deriv, hq.deriv, Matrix.mul_add, Matrix.add_mul,
      ← Matrix.mul_assoc, hL, two_smul, Fin.sum_univ_two]
    abel

lemma Connection.kronecker [DecidableEq n] [DecidableEq q]
    (hp : Connection P A z) (hq : Connection Q B z) :
    Connection (fun x => P x ⊗ₖ Q x)
      (fun d => (A d ⊗ₖ 1) + (1 ⊗ₖ B d)) z := by
  refine hp.bilin hq (clm₂ (E := Matrix m n 𝕜) (F := Matrix p q 𝕜)
    (G := Matrix (m × p) (n × q) 𝕜) kroneckerBilinear) _ ?_
  intro d X Y
  change (X ⊗ₖ Y) * ((A d ⊗ₖ 1) + (1 ⊗ₖ B d)) =
    X ⊗ₖ (Y * B d) + (X * A d) ⊗ₖ Y
  rw [Matrix.mul_add, ← mul_kronecker_mul, ← mul_kronecker_mul, Matrix.mul_one,
    Matrix.mul_one, add_comm]

lemma HarmonicAt.kronecker (hp : HarmonicAt P z) (hq : HarmonicAt Q z) :
    HarmonicAt (fun x => P x ⊗ₖ Q x) z := by
  classical
  exact (hp.choose_spec.kronecker hq.choose_spec).harmonicAt

/-! ## Log energy is subharmonic -/

open scoped ComplexOrder

def energy (x : n → 𝕜) : Matrix n n 𝕜 →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun M := RCLike.re (star x ⬝ᵥ (M *ᵥ x))
    map_add' M N := by simp [add_mulVec, dotProduct_add]
    map_smul' t M := by simp [smul_mulVec, dotProduct_smul]; exact RCLike.reCLM.map_smul t _
  }

theorem energy_apply (x : n → 𝕜) (M : Matrix n n 𝕜) :
    energy x M = RCLike.re (star x ⬝ᵥ (M *ᵥ x)) := rfl

theorem energy_nonneg (x : n → 𝕜) {M : Matrix n n 𝕜} (hm : M.PosSemidef) :
    0 ≤ energy x M := hm.re_dotProduct_nonneg x

theorem energy_eq_zero (x : n → 𝕜) {M : Matrix n n 𝕜} (hm : M.PosSemidef) :
    energy x M = 0 ↔ M *ᵥ x = 0 := by
  rw [← hm.dotProduct_mulVec_zero_iff, energy_apply]
  have := (RCLike.nonneg_iff.mp (hm.dotProduct_mulVec_nonneg x)).2
  rw [RCLike.ext_iff (z := star x ⬝ᵥ (M *ᵥ x))]
  simp [this]

private lemma cauchy_re {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
    (x y : E) :
    RCLike.re ⟪x, y⟫_𝕜 ^ 2 ≤ RCLike.re ⟪x, x⟫_𝕜 * RCLike.re ⟪y, y⟫_𝕜 := by
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq, ← mul_pow, ← sq_abs (RCLike.re _)]
  exact pow_le_pow_left₀ (abs_nonneg _) ((RCLike.abs_re_le_norm _).trans
    (norm_inner_le_norm (𝕜 := 𝕜) x y)) 2

lemma energy_cauchy (x y : n → 𝕜) {M : Matrix n n 𝕜} (hm : M.PosSemidef) :
    RCLike.re (star x ⬝ᵥ (M *ᵥ y)) ^ 2 ≤ energy x M * energy y M := by
  simp only [energy_apply, dotProduct_comm (star x), dotProduct_comm (star y)]
  exact @cauchy_re 𝕜 _ (n → 𝕜) (M.toSeminormedAddCommGroup hm)
    (M.toInnerProductSpace hm) x y

lemma energy_square (x : n → 𝕜) {M A : Matrix n n 𝕜} (hM : M.IsHermitian)
    (h : (M * A).IsHermitian) :
    energy (A *ᵥ x) M = energy x (M * (A * A)) := by
  have eq : Aᴴ * M = M * A := by simpa [hM.eq] using h.eq
  rw [energy_apply, energy_apply, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, eq,
      mulVec_mulVec, Matrix.mul_assoc]

variable {M : ℂ → Matrix n n 𝕜}

lemma Connection.hermitian (h : Connection M A z)
    (hM : ∀ᶠ w in 𝓝 z, (M w).IsHermitian) (d : ℂ) :
    (M z * A d).IsHermitian := by
  let L : Matrix n n 𝕜 →L[ℝ] Matrix n n 𝕜 :=
    (starL' ℝ).toContinuousLinearMap
  have eq : L ∘ M =ᶠ[𝓝 z] M := hM
  rw [← h.deriv]
  change L (fderiv ℝ M z d) = _
  calc
    _ = fderiv ℝ (L ∘ M) z d := (DFunLike.congr_fun
      (L.hasFDerivAt.comp z h.differentiableAt.hasFDerivAt).fderiv d).symm
    _ = _ := by rw [eq.fderiv_eq]

lemma Connection.lap_energy (h : Connection M A z)
    (hM : ∀ᶠ w in 𝓝 z, (M w).IsHermitian) (x : n → 𝕜) :
    Δ (fun w => energy x (M w)) z =
      energy (A 1 *ᵥ x) (M z) + energy (A Complex.I *ᵥ x) (M z) := by
  calc
    _ = energy x (Δ M z) := h.contDiffAt.laplacian_CLM_comp_left
    _ = _ := by
      rw [h.lap, Matrix.mul_add, map_add,
        energy_square _ hM.self_of_nhds (h.hermitian hM 1),
        energy_square _ hM.self_of_nhds (h.hermitian hM Complex.I)]

lemma lap_log {g : ℂ → ℝ} (hg : ContDiffAt ℝ 2 g z) (hz : g z ≠ 0) :
    Δ (fun w => Real.log (g w)) z =
      (Δ g z * g z - (fderiv ℝ g z 1 ^ 2 + fderiv ℝ g z Complex.I ^ 2)) / (g z)^2 := by
  have h (L : ℂ →L[ℝ] ℝ) : L 1 ^ 2 + L Complex.I ^ 2 = ‖L‖ ^ 2 := by
    simpa [Fin.sum_univ_two] using
      Complex.orthonormalBasisOneI.sum_sq_inner_left ((toDual ℝ ℂ).symm L)
  rw [h]
  change Δ (Real.log ∘ g) z = _
  rw [Lap.scalar_comp (Real.contDiffAt_log.mpr hz) hg, funext Real.deriv_log, deriv_inv,
    smul_eq_mul, smul_eq_mul]
  field_simp
  ring

lemma Connection.lap_log_energy (h : Connection M A z)
    (hM : ∀ᶠ w in 𝓝 z, (M w).PosSemidef) (x : n → 𝕜) :
    let f (w : ℂ) := Real.log (1 + energy x (M w))
    ContDiffAt ℝ 2 f z ∧ 0 ≤ Δ f z ∧
      (Δ f z = 0 → M z *ᵥ (A 1 *ᵥ x) = 0 ∧ M z *ᵥ (A Complex.I *ᵥ x) = 0) := by
  let g (w : ℂ) := energy x (M w)
  have hg : ContDiffAt ℝ 2 g z :=
    (energy x).contDiff.contDiffAt.comp z h.contDiffAt
  let u (w : ℂ) := 1 + g w
  have hu : ContDiffAt ℝ 2 u z := contDiffAt_const.add hg
  have hm := hM.self_of_nhds
  have hz : u z ≠ 0 := (add_pos_of_pos_of_nonneg one_pos (energy_nonneg x hm)).ne'
  intro f
  refine ⟨hu.log hz, ?_⟩
  have hd (d : ℂ) : fderiv ℝ u z d ^ 2 ≤ g z * energy (A d *ᵥ x) (M z) := by
    have : fderiv ℝ u z d = energy x (fderiv ℝ M z d) :=
      DFunLike.congr_fun (((energy x).hasFDerivAt.comp z
        h.differentiableAt.hasFDerivAt).const_add (1 : ℝ)).fderiv d
    rw [this, h.deriv, energy_apply, ← mulVec_mulVec]
    exact energy_cauchy x (A d *ᵥ x) hm
  have lap : Δ u z = energy (A 1 *ᵥ x) (M z) + energy (A Complex.I *ᵥ x) (M z) := by
    change Δ ((fun _ : ℂ => (1 : ℝ)) + g) z = _
    rw [contDiffAt_const.laplacian_add hg, laplacian_const, Pi.zero_apply, zero_add]
    exact h.lap_energy (hM.mono fun _ h => h.isHermitian) x
  have hl : Δ u z ≤ Δ f z * u z ^ 2 := by
    change Δ u z ≤ Δ (fun w => Real.log (u w)) z * _
    rw [lap_log hu hz, div_mul_cancel₀ _ (pow_ne_zero _ hz), lap]
    simp only [u]
    linarith only [hd 1, hd Complex.I]
  have nn1 := energy_nonneg (A 1 *ᵥ x) hm
  have nni := energy_nonneg (A Complex.I *ᵥ x) hm
  rw [lap] at hl
  constructor
  · exact nonneg_of_mul_nonneg_left ((add_nonneg nn1 nni).trans hl) (sq_pos_of_ne_zero hz)
  · intro hzero
    rw [hzero, zero_mul] at hl
    rw [← energy_eq_zero _ hm, ← energy_eq_zero _ hm]
    exact (add_eq_zero_iff_of_nonneg nn1 nni).mp (hl.antisymm (add_nonneg nn1 nni))

end OAI.NumberTheory.Transcendence.HarmonicMetric
