module

public import OAI.Yamabe.Monopole.AlmostKahlerOrbits
import OAI.Yamabe.Manifolds.Alternating.LowDegree

namespace OAI

/-!
# Well-definedness and invariance of torsion sizes

Evaluate an invariant vector formula for the short part. With b = torque
in an adapted frame θ, u = θ⁻¹ Re b, v = θ⁻¹ Im b, we have

  4 short(b)² = ‖b‖² − 2 ω(u,v).

The vectors u,v express the real and imaginary parts of the map on covectors
α ↦ N ∧ α, scalarized by common oriented volume.
-/

set_option autoImplicit false

public section

namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

open Complex (I)
open scoped ComplexConjugate

section frame

variable (θ : E →L[ℝ] E4)

/-- The dual frame to a coframe θ. -/
@[expose] noncomputable def frame (i : Fin 4) : E := θ.inverse (E4.basis i)

theorem to1_co (j : Fin 4) (x : E) : Alternating.to1 (co θ j) x = θ x j := rfl

theorem to1_zip_co (j k : Fin 4) (x : E) :
    Alternating.to1 (zip (co θ j) (co θ k)) x = θ x j + I * θ x k := rfl

theorem omega_apply (v : Fin 2 → E) :
    omega θ v = θ (v 0) 0 * θ (v 1) 1 - θ (v 1) 0 * θ (v 0) 1 +
      (θ (v 0) 2 * θ (v 1) 3 - θ (v 1) 2 * θ (v 0) 3) := by
  simp only [omega, ContinuousAlternatingMap.add_apply, Alternating.scalarWedge_one_one, to1_co, smul_eq_mul]

theorem beta_apply (v : Fin 2 → E) :
    beta θ v = (θ (v 0) 0 + I * θ (v 0) 1) * (θ (v 1) 2 + I * θ (v 1) 3) -
      (θ (v 1) 0 + I * θ (v 1) 1) * (θ (v 0) 2 + I * θ (v 0) 3) := by
  simp only [beta, Alternating.wedge_one_one, to1_zip_co]
  rfl

theorem omega_comp (L : F →L[ℝ] E) :
    omega (θ ∘L L) = Alternating.pull L (omega θ) := by
  ext v
  change _ = omega θ (L ∘ v)
  rw [omega_apply, omega_apply]
  rfl

theorem beta_comp (L : F →L[ℝ] E) :
    beta (θ ∘L L) = Alternating.pull L (beta θ) := by
  ext v : 1
  change _ = beta θ (L ∘ v)
  rw [beta_apply, beta_apply]
  rfl

theorem pull_ofFrame (q : ℝ) (N₀ N : Alternating E ℂ 3) (L : F →L[ℝ] E) :
    pull L (ofFrame θ q N₀ N) =
      ofFrame (θ ∘L L) q (Alternating.pull L N₀) (Alternating.pull L N) := by
  refine TwistedAlmostKahler.ext rfl ?_
  simp only [ofFrame, pull, omega_comp, beta_comp]
  exact image_orbit ..

private theorem det_apply (v : Fin 4 → E4) (ρ : Alternating E4 ℝ 4) :
    ρ v = ρ E4.basis * E4.basis.toBasis.det v :=
  DFunLike.congr_fun
    (AlternatingMap.eq_smul_basis_det E4.basis.toBasis ρ.toAlternatingMap) v

theorem omega_sq_apply (v : Fin 4 → E) :
    Alternating.scalarWedge (omega θ) (omega θ) v = 2 * E4.basis.toBasis.det (θ ∘ v) := by
  have h := omega_comp (ContinuousLinearMap.id ℝ E4) θ
  rw [ContinuousLinearMap.id_comp] at h
  rw [h, ← Alternating.pull_scalarWedge]
  let w := omega (ContinuousLinearMap.id ℝ E4)
  have htop : Alternating.scalarWedge w w E4.basis = 2 := by
    simp +decide [w, Alternating.scalarWedge_two_two, omega_apply]
    norm_num
  change Alternating.scalarWedge w w (θ ∘ v) = _
  rw [det_apply, htop]

theorem apply_frame (hθ : θ.IsInvertible) (i : Fin 4) :
    θ (frame θ i) = E4.basis i :=
  hθ.self_apply_inverse _

theorem omega_sq_frame (hθ : θ.IsInvertible) :
    Alternating.scalarWedge (omega θ) (omega θ) (frame θ) = 2 := by
  rw [omega_sq_apply, show θ ∘ frame θ = E4.basis.toBasis from funext (apply_frame θ hθ),
    Module.Basis.det_self, mul_one]

theorem omega_ne_zero (hθ : θ.IsInvertible) : omega θ ≠ 0 := by
  intro hzero
  have h := omega_apply θ ![frame θ 0, frame θ 1]
  simp +decide [hzero, apply_frame _ hθ] at h

private theorem eval_frame_eq (θ' : E →L[ℝ] E4) (hθ : θ.IsInvertible) (hθ' : θ'.IsInvertible)
    (h : omega θ' = omega θ ∨ omega θ' = -omega θ) (ρ : Alternating E ℝ 4) :
    ρ (frame θ') = ρ (frame θ) := by
  have htop : Alternating.scalarWedge (omega θ) (omega θ) (frame θ') = 2 := by
    have H := omega_sq_frame θ' hθ'
    rcases h with h | h <;> simpa [h] using H
  rw [omega_sq_apply] at htop
  have hc := det_apply (θ ∘ frame θ') (Alternating.pull θ.inverse ρ)
  rw [show E4.basis.toBasis.det (θ ∘ frame θ') = 1 by linarith only [htop], mul_one] at hc
  change ρ (fun i => θ.inverse (θ (frame θ' i))) = ρ (frame θ) at hc
  simpa only [hθ.inverse_apply_self] using hc

end frame

section torque

variable (θ : E →L[ℝ] E4) (N : Alternating E ℂ 3)

theorem wedgeCoefficients_apply (i : Fin 4) :
    wedgeCoefficients θ N i = -Alternating.scalarWedge (co θ i) N (frame θ) := rfl

theorem wedgeCoefficients_map (f : ℂ →L[ℝ] ℂ) (i : Fin 4) :
    wedgeCoefficients θ (Alternating.map f N) i = f (wedgeCoefficients θ N i) := by
  rw [wedgeCoefficients_apply, wedgeCoefficients_apply, ← Alternating.map_scalarWedge, map_neg]
  rfl

theorem wedgeCoefficients_smul (z : ℂ) :
    wedgeCoefficients θ (z • N) = z • wedgeCoefficients θ N := by
  ext i : 1
  exact wedgeCoefficients_map θ N (ContinuousLinearMap.mul ℝ ℂ z) i

theorem wedgeCoefficients_bar (i : Fin 4) :
    wedgeCoefficients θ (bar N) i = conj (wedgeCoefficients θ N i) :=
  wedgeCoefficients_map θ N Complex.conjCLE i

theorem wedgeCoefficients_entries (hθ : θ.IsInvertible) (i : Fin 4) :
    let e := frame θ
    wedgeCoefficients θ N i =
    ![-N ![e 1, e 2, e 3], N ![e 0, e 2, e 3], -N ![e 0, e 1, e 3], N ![e 0, e 1, e 2]] i := by
  dsimp only
  rw [wedgeCoefficients_apply, Alternating.scalarWedge_one_three]
  simp only [to1_co, apply_frame θ hθ]
  fin_cases i <;> simp +decide

/-- Pairing with a complex one-form in the oriented frame. -/
theorem wedge_wedgeCoefficients (τ : Alternating E ℂ 1) (hθ : θ.IsInvertible) :
    Alternating.wedge (ContinuousLinearMap.mul ℝ ℂ) N τ (frame θ) =
      ∑ i, wedgeCoefficients θ N i * Alternating.to1 τ (frame θ i) := by
  rw [Alternating.wedge_three_one, Fin.sum_univ_four]
  simp [wedgeCoefficients_entries _ _ hθ]
  ring

theorem swedge_wedgeCoefficients (τ : Alternating E ℝ 1) (hθ : θ.IsInvertible) :
    -Alternating.scalarWedge τ N (frame θ) =
      ∑ i, Alternating.to1 τ (frame θ i) • wedgeCoefficients θ N i := by
  rw [Alternating.scalarWedge_one_three, Fin.sum_univ_four]
  simp [wedgeCoefficients_entries _ _ hθ]
  ring

end torque

section cost

variable (θ : E →L[ℝ] E4) (N : Alternating E ℂ 3)

/-- The real vector corresponding to a chosen real component of the torque. -/
private noncomputable def vec (p : ℂ →L[ℝ] ℝ) : E :=
  ∑ i, p (wedgeCoefficients θ N i) • frame θ i

private theorem eval_vec (p : ℂ →L[ℝ] ℝ) (hθ : θ.IsInvertible) (i : Fin 4) :
    θ (vec θ N p) i = p (wedgeCoefficients θ N i) := by
  simp [vec, apply_frame _ hθ]

private theorem eq_of_eval (hθ : θ.IsInvertible) (u v : E)
    (h : ∀ i, θ u i = θ v i) : u = v :=
  Function.LeftInverse.injective hθ.inverse_apply_self (Rn.ext h)

private theorem vec_dual (p : ℂ →L[ℝ] ℝ) (α : E →L[ℝ] ℝ) (hθ : θ.IsInvertible) :
    α (vec θ N p) = (Alternating.map p (-Alternating.scalarWedge (Alternating.of1 α) N)) (frame θ) := by
  change _ = p (-Alternating.scalarWedge (Alternating.of1 α) N (frame θ))
  rw [swedge_wedgeCoefficients _ _ _ hθ]
  change _ = p (∑ i, α (frame θ i) • wedgeCoefficients θ N i)
  simp only [vec, map_sum, map_smul]
  simp only [smul_eq_mul, mul_comm]

private theorem vec_eq (θ' : E →L[ℝ] E4) (hθ : θ.IsInvertible)
    (hθ' : θ'.IsInvertible) (h : omega θ' = omega θ ∨ omega θ' = -omega θ)
    (p : ℂ →L[ℝ] ℝ) :
    vec θ' N p = vec θ N p := by
  apply eq_of_eval θ hθ
  intro i
  let α := Rn.proj i ∘L θ
  change α _ = α _
  rw [vec_dual θ' N p α hθ', vec_dual θ N p α hθ]
  exact eval_frame_eq θ θ' hθ hθ' h _

open Complex (reCLM imCLM)

private theorem vec_bar_re :
    vec θ (bar N) reCLM = vec θ N reCLM := by
  simp [vec, wedgeCoefficients_bar]

private theorem vec_bar_im :
    vec θ (bar N) imCLM = -vec θ N imCLM := by
  simp [vec, wedgeCoefficients_bar]

open scoped RealInnerProductSpace in
private theorem norm_formula (hθ : θ.IsInvertible) :
    ‖wedgeCoefficients θ N‖ ^ 2 =
      gram θ (vec θ N reCLM) (vec θ N reCLM) +
      gram θ (vec θ N imCLM) (vec θ N imCLM) := by
  have G (p : ℂ →L[ℝ] ℝ) :
      gram θ (vec θ N p) (vec θ N p) = ∑ i, (p (wedgeCoefficients θ N i)) ^ 2 := by
    change ⟪θ _, θ _⟫ = _
    rw [Rn.inner_eq_sum]
    simp only [eval_vec _ _ _ hθ, sq]
  rw [EuclideanSpace.norm_sq_eq, G, G, ← Finset.sum_add_distrib]
  simp only [Complex.sq_norm, Complex.normSq_apply]
  simp [sq]

private theorem short_formula (hθ : θ.IsInvertible) :
    Calibration.short (wedgeCoefficients θ N) ^ 2 =
      (‖wedgeCoefficients θ N‖ ^ 2 - 2 * omega θ ![vec θ N reCLM, vec θ N imCLM]) / 4 := by
  rw [Calibration.short_sq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, omega_apply]
  simp [Complex.sq_norm, Complex.normSq_apply, eval_vec _ _ _ hθ]
  ring

end cost

section sizes

variable (θ : E →L[ℝ] E4) (N₀ N : Alternating E ℂ 3)

theorem sizes_smul (z : ℂ) (hz : ‖z‖ = 1) :
    sizes θ (z • N₀) (z • N) = sizes θ N₀ N := by
  have aux (b c : ℂ) : ‖z * b + I * (z * c)‖ = ‖b + I * c‖ := by
    rw [show z * b + I * (z * c) = z * (b + I * c) by ring, norm_mul, hz, one_mul]
  have H (v : Calibration.WedgeCoefficients) : Calibration.short (z • v) = Calibration.short v := by
    simp [Calibration.short, aux]
  simp [sizes, wedgeCoefficients_smul, norm_smul, hz, H]

variable (θ' : E →L[ℝ] E4)

private theorem sizes_ext {N₀' N' : Alternating E ℂ 3}
    (hbare : ‖wedgeCoefficients θ' N₀'‖ ^ 2 = ‖wedgeCoefficients θ N₀‖ ^ 2)
    (hnorm : ‖wedgeCoefficients θ' N'‖ ^ 2 = ‖wedgeCoefficients θ N‖ ^ 2)
    (hp : Calibration.short (wedgeCoefficients θ' N') ^ 2 = Calibration.short (wedgeCoefficients θ N) ^ 2) :
    sizes θ' N₀' N' = sizes θ N₀ N :=
  Torsion.ext
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hbare)
    ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm)
    ((sq_eq_sq₀ (Calibration.short_nonneg _) (Calibration.short_nonneg _)).mp hp)

theorem sizes_eq_of_omega (hθ : θ.IsInvertible) (hθ' : θ'.IsInvertible)
    (hg : gram θ' = gram θ) (h : omega θ' = omega θ) :
    sizes θ' N₀ N = sizes θ N₀ N := by
  have nt (M : Alternating E ℂ 3) : ‖wedgeCoefficients θ' M‖ ^ 2 = ‖wedgeCoefficients θ M‖ ^ 2 := by
    rw [norm_formula _ _ hθ', norm_formula _ _ hθ, hg]
    simp only [vec_eq _ _ _ hθ hθ' (Or.inl h)]
  refine sizes_ext _ _ _ _ (nt _) (nt _) ?_
  rw [short_formula _ _ hθ', short_formula _ _ hθ, nt, h]
  simp only [vec_eq _ _ _ hθ hθ' (Or.inl h)]

theorem sizes_bar (hθ : θ.IsInvertible) (hθ' : θ'.IsInvertible)
    (hg : gram θ' = gram θ) (h : omega θ' = -omega θ) :
    sizes θ' (bar N₀) (bar N) = sizes θ N₀ N := by
  have nt (M : Alternating E ℂ 3) : ‖wedgeCoefficients θ' (bar M)‖ ^ 2 = ‖wedgeCoefficients θ M‖ ^ 2 := by
    rw [norm_formula _ _ hθ', norm_formula _ _ hθ, hg, vec_bar_re, vec_bar_im]
    simp [vec_eq _ _ _ hθ hθ' (Or.inr h)]
  refine sizes_ext _ _ _ _ (nt _) (nt _) ?_
  have H (x y : E) : omega θ ![x, -y] = -omega θ ![x, y] := by
    simp [omega_apply]; ring
  rw [short_formula _ _ hθ', short_formula _ _ hθ, nt, h, vec_bar_re, vec_bar_im]
  simp [vec_eq _ _ _ hθ hθ' (Or.inr h), H]

end sizes

section torsion

variable {g : Gram E} {a : TwistedAlmostKahler E} {θ θ' : E →L[ℝ] E4} {N₀ N N₀' N' : Alternating E ℂ 3}

theorem Represents.sizes_eq (h : Represents g a θ N₀ N) (h' : Represents g a θ' N₀' N') :
    sizes θ' N₀' N' = sizes θ N₀ N := by
  have H := h'.mem
  rw [h.formOrbit] at H
  have hg := h'.metric.symm.trans h.metric
  rcases H with ⟨z, hz, e | e⟩ <;>
    simp only [Prod.mk.injEq] at e <;>
    rcases e with ⟨hw, -, rfl, rfl⟩ <;>
    rw [sizes_smul _ _ _ _ hz]
  · exact sizes_eq_of_omega _ _ _ _ h.inv h'.inv hg hw
  · exact sizes_bar _ _ _ _ h.inv h'.inv hg hw

theorem Represents.torsion_eq (h : Represents g a θ N₀ N) :
    torsion g a = sizes θ N₀ N := by
  unfold torsion
  split
  next hh =>
    obtain ⟨θ', M₀, M, h', e⟩ := hh.choose_spec
    exact e.trans (h.sizes_eq h')
  next hn => exact (hn ⟨_, θ, N₀, N, h, rfl⟩).elim

private theorem torsion_eq_zero (h : ¬ ∃ θ N₀ N, Represents g a θ N₀ N) :
    torsion g a = ⟨0, 0, 0⟩ := by
  unfold torsion
  rw [dite_eq_right]
  rintro ⟨_, θ, N₀, N, hr, -⟩
  exact h ⟨θ, N₀, N, hr⟩

theorem torsion_bounds (g : Gram E) (a : TwistedAlmostKahler E) :
    0 ≤ (torsion g a).bare ∧ 0 ≤ (torsion g a).p ∧
      (torsion g a).p ≤ (torsion g a).norm := by
  by_cases h : ∃ θ N₀ N, Represents g a θ N₀ N
  · obtain ⟨θ, M₀, M, h⟩ := h
    rw [h.torsion_eq]
    exact ⟨norm_nonneg _, Calibration.short_nonneg _, Calibration.short_le_norm _⟩
  · rw [torsion_eq_zero h]
    exact ⟨le_rfl, le_rfl, le_rfl⟩

theorem Represents.pull (h : Represents g a θ N₀ N) (L : F →L[ℝ] E) (hL : L.IsInvertible) :
    Represents (g.pull L) (a.pull L) (θ ∘L L) (Alternating.pull L N₀) (Alternating.pull L N) := by
  rw [← h.ofFrame_eq, h.metric, pull_ofFrame, ← gram_comp]
  exact represents_ofFrame _ _ _ _ (h.inv.comp hL)

theorem wedgeCoefficients_pull (L : F →L[ℝ] E) (θ : E →L[ℝ] E4) (N : Alternating E ℂ 3)
    (hL : L.IsInvertible) (hθ : θ.IsInvertible) :
    wedgeCoefficients (θ ∘L L) (Alternating.pull L N) = wedgeCoefficients θ N := by
  have he : L ∘ frame (θ ∘L L) = frame θ := by
    funext i
    apply Function.LeftInverse.injective hθ.inverse_apply_self
    rw [apply_frame _ hθ]
    exact apply_frame _ (hθ.comp hL) i
  ext i : 1
  rw [wedgeCoefficients_apply, wedgeCoefficients_apply, show co (θ ∘L L) i = Alternating.pull L (co θ i) from rfl,
      ← Alternating.pull_scalarWedge]
  change -Alternating.scalarWedge (co θ i) N (L ∘ frame (θ ∘L L)) = _
  rw [he]

theorem torsion_pull (L : F →L[ℝ] E) (g : Gram E) (a : TwistedAlmostKahler E) (hL : L.IsInvertible) :
    torsion (g.pull L) (a.pull L) = torsion g a := by
  by_cases h : ∃ θ N₀ N, Represents g a θ N₀ N
  · obtain ⟨θ, M₀, M, h⟩ := h
    rw [(h.pull L hL).torsion_eq, h.torsion_eq]
    simp only [sizes, wedgeCoefficients_pull _ _ _ hL h.inv]
  · rw [torsion_eq_zero h]
    apply torsion_eq_zero
    rintro ⟨θ, M₀, M, h'⟩
    have hh := h'.pull L.inverse hL.inverse
    have hgg : (g.pull L).pull L.inverse = g := by
      ext x y
      change g (L (L.inverse x)) (L (L.inverse y)) = _
      simp only [hL.self_apply_inverse]
    rw [hgg, ← pull_comp, show L ∘L L.inverse = .id ℝ E from
      ContinuousLinearMap.ext hL.self_apply_inverse, pull_id] at hh
    exact h ⟨_, _, _, hh⟩

theorem bound_pull_iff {L : F →L[ℝ] E} {B C : ℝ} (hL : L.IsInvertible) :
    Bound B C (g.pull L) (a.pull L) ↔ Bound B C g a := by
  constructor <;> rintro ⟨hq, hb, hn, hp⟩ <;> refine ⟨hq, ?_, ?_, ?_⟩ <;>
    simp only [torsion_pull _ _ _ hL] at * <;> assumption

theorem Bound.pull {B C : ℝ} (h : Bound B C g a) (L : F →L[ℝ] E) (hL : L.IsInvertible) :
    Bound B C (g.pull L) (a.pull L) := (bound_pull_iff hL).2 h

end torsion

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
