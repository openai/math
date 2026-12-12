module

public import OAI.Yamabe.Manifolds.LaplacianOperators
public import OAI.Yamabe.Rn.Coordinates
import OAI.Yamabe.Manifolds.BundleTangentRegularity
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.IsGramFrame.ParsevalFrames
import OAI.Yamabe.Manifolds.IsGram.EndomorphismTrace
import OAI.Yamabe.Manifolds.Bundle.CovariantDerivative
import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
import OAI.Yamabe.Manifolds.Riemannian.LeviCivita
import OAI.Yamabe.Manifolds.Riemannian.TensorAlgebra
import OAI.Yamabe.Manifolds.LaplacianCurvature
import OAI.Yamabe.Manifolds.LaplacianProduct
import OAI.Yamabe.Manifolds.LaplacianRegularity
import OAI.Yamabe.Manifolds.LaplacianMusical

/-!
# Conformal change of scalar curvature in dimension four

For a smooth positive function `u`, the scalar curvature of `u²g`
satisfies `S(u²g) u³ = −6 Δ_g u + S(g) u`. The Laplacian is the trace
of the Hessian, and the round sphere has positive scalar curvature.

The isometry `z ↦ u z` lets us compare the two Levi-Civita connections.
Differentiating their difference and alternating compares the sectional
curvatures. In dimension four the terms quadratic in the gradient cancel
when we sum over an orthonormal frame.
-/

namespace OAI

noncomputable section

namespace Yamabe.Conformal

open Manifolds Filter Set Topology
open scoped Yamabe.NormedInstances

set_option maxSynthPendingDepth 8

section

variable {X E : Type*} [TopologicalSpace X] [Space X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {g : Riemannian X} {u : X → ℝ} {x : X}

/-- Conformal metric `u² g`. -/
@[expose] public def scale (g : Riemannian X) (u : X → ℝ) : Riemannian X :=
  fun x => (u x) ^ 2 • g x

/-- Smooth positive conformal factor gives a smooth metric. -/
public lemma smooth_scale (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hpos : ∀ x, 0 < u x) :
    (scale g u).SmoothMetric ⊤ :=
  fun x => (hg x).smul ((hu.pow 2) x) (pow_pos (hpos x) _)

namespace Rescaling

/-! ## Vector field calculus -/

private abbrev covariant (g : Riemannian X) := (tangentBundle X).covariantDerivative g.leviCivita
private abbrev hessian (g : Riemannian X) := (tangentBundle X).hessian g g.leviCivita

variable [RegularModel X ⊤]

private lemma covariant_smul {z : X → E}
    (hu : SmoothAt 1 u x) (hz : (tangentBundle X).SmoothSectionAt 1 z x) (v : E) :
    covariant g (u • z) x v =
      u x • covariant g z x v + diff u x v • z x :=
  DFunLike.congr_fun
    (Bundle.covariantDerivativeWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ (A := g.leviCivita)
      (tangentBundle_frame_self x) hu hz) v

private lemma covariant_linear_combination {z f p q : X → E}
    (hf : (tangentBundle X).SmoothSectionAt 1 f x)
    (hp : (tangentBundle X).SmoothSectionAt 1 p x) (hq : (tangentBundle X).SmoothSectionAt 1 q x)
    (he : z =ᶠ[𝓝 x] f + (p - q)) (v : E) :
    covariant g z x v = covariant g f x v + (covariant g p x v - covariant g q x v) := by
  unfold covariant Bundle.covariantDerivative
  rw [Bundle.covariantDerivativeWithin_congr (mem_univ _) rfl (he.filter_mono nhdsWithin_le_nhds),
    Bundle.covariantDerivativeWithin_add (w := p - q)
      (mem_univ _) uniqueDiffOnLeaves_univ hf (hp.sub hq),
    Bundle.covariantDerivativeWithin_sub (mem_univ _) uniqueDiffOnLeaves_univ hp hq]
  rfl

variable [FiniteDimensional ℝ E]

private lemma hessian_apply (hg : g.SmoothMetric ⊤)
    {z w : X → E} (hz : (tangentBundle X).SmoothSectionAt 2 z x)
    (hw : (tangentBundle X).SmoothSectionAt 1 w x) (v : E) :
    hessian g z x v (w x) =
      covariant g (fun y => covariant g z y (w y)) x v - covariant g z x (covariant g w x v) :=
  Bundle.hessian_apply_field (regular_tangentBundle X x)
    ((hg.of_le le_top x).smoothConnectionAt_leviCivita 1) hz hw v

private lemma hessian_commutator (hg : g.SmoothMetric ⊤)
    {z : X → E} (hz : (tangentBundle X).SmoothSectionAt 2 z x) (v w : E) :
    hessian g z x v w - hessian g z x w v = g.curvature x v w (z x) := by
  rw [Riemannian.curvature_apply]
  exact Bundle.hessian_skew (regular_tangentBundle X x) (hg.of_le le_top x)
    ((hg.of_le le_top x).smoothConnectionAt_leviCivita 1) hz v w

private lemma exists_normal_extension (g : Riemannian X) (x : X) (v : E) :
    ∃ z : X → E, z x = v ∧ (tangentBundle X).SmoothSectionAt 2 z x ∧ covariant g z x = 0 := by
  obtain ⟨e, he, hex, hn⟩ :=
    (tangentBundle X).normal_frame 2 (mem_univ _) uniqueDiffOnLeaves_univ
      (tangentBundle_frame_self x) g.leviCivita
  have hz := he.cle_apply (smoothWithin_const (y := v))
  refine ⟨_, ?_, hz, ?_⟩
  · rw [hex]; rfl
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  unfold covariant Bundle.covariantDerivative
  rw [Bundle.covariantDerivativeWithin_normal (mem_univ _) uniqueDiffOnLeaves_univ
    (tangentBundle_frame_self x) (he.of_le h12) hex hn (hz.of_le h12)]
  simp [diffWithin_const]

/-! ## Change in connection -/

local notation "g'" => scale g u
local notation "b" => gradient g u

variable (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hpos : ∀ x, 0 < u x)
include hg hu hpos

private lemma leviCivita_change (x : X) (v z : E) :
    u x • ((g').leviCivita x v z - g.leviCivita x v z) =
      g x (b x) v • z + g x (b x) z • v - g x v z • b x := by
  have hg₁ : g.SmoothMetricAt 1 x := hg.of_le le_top x
  have hu₁ : SmoothAt 1 u x := hu.of_le le_top x
  -- Metricity of g gives the derivative of the new metric.
  have de (a : E) :
      (tangentBundle X).gram.covariantDerivativeWithin g.leviCivita.gram (g') univ x a =
        (2 * u x * g x (b x) a) • g x := by
    have hs : (tangentBundle X).gram.frame x x = 1 :=
      ((regular_tangentBundle (n := 1) X).regularWithin.hom
        ((regular_tangentBundle X).regularWithin.hom Bundle.regularWithin_one)).self (s := univ)
    have hb : g x (b x) = diffWithin u univ x := (hg.isGram x).apply_inverse _
    unfold scale
    rw [Bundle.covariantDerivativeWithin_smul (mem_univ _) uniqueDiffOnLeaves_univ hs
      (hu₁.pow 2) hg₁.smoothSectionWithin,
      hg₁.leviCivitaWithin_metric (mem_univ _) uniqueDiffOnLeaves_univ, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply,
      diffWithin_pow_apply (mem_univ _) uniqueDiffOnLeaves_univ hu₁, hb]
    norm_num
  -- Relative Koszul formula tested against the new metric.
  have hi := (smooth_scale hg hu hpos).isGram x
  apply hi.ext_left
  intro w
  nth_rw 1 [Riemannian.leviCivita]
  rw [Riemannian.leviCivitaWithin_eq_add hi g.leviCivita hg₁.leviCivita_symm, add_apply, add_apply,
    add_sub_cancel_left, map_smul, smul_apply, Riemannian.apply_christoffel hi,
    de, de, de]
  simp only [scale, smul_apply, map_sub, sub_apply, map_add, add_apply,
    map_smul, smul_eq_mul]
  ring

private lemma covariant_difference (z : X → E) (x : X) (v : E) :
    u x • covariant g z x v =
      u x • covariant (g') z x v +
        (g x v (z x) • b x - g x (b x) (z x) • v - g x (b x) v • z x) := by
  have eqn :
      covariant (g') z x v = covariant g z x v +
        ((g').leviCivita x v (z x) - g.leviCivita x v (z x)) := by
    simp only [covariant, Bundle.covariantDerivative, Bundle.covariantDerivativeWithin,
      add_apply, ContinuousLinearMap.flip_apply]
    abel
  rw [eqn, smul_add, leviCivita_change hg hu hpos]
  abel

private lemma covariant_change {z : X → E} (hz : (tangentBundle X).SmoothSectionAt 1 z x) (v : E) :
    covariant g (u • z) x v =
      u x • covariant (g') z x v + (g x v (z x) • b x - g x (b x) (z x) • v) := by
  have hb : g x (b x) = diff u x := (hg.isGram x).apply_inverse _
  rw [covariant_smul (hu.of_le le_top x) hz, covariant_difference hg hu hpos, ← hb]
  abel

/-! ## Second derivative, compared on fields normal for the new metric -/

private lemma hessian_change
    {z : X → E} (hz : (tangentBundle X).SmoothSectionAt 2 z x)
    (hn : covariant (g') z x = 0) (v w₀ : E) :
    hessian g (u • z) x v w₀ - u x • hessian (g') z x v w₀ =
      (g x w₀ (z x) • covariant g b x v + g x w₀ (covariant g z x v) • b x)
        - (g x (covariant g b x v) (z x) + g x (b x) (covariant g z x v)) • w₀ := by
  obtain ⟨w, rfl, hw₂, hw0⟩ := exists_normal_extension g x w₀
  have hg₁ : g.SmoothMetricAt 1 x := hg.of_le le_top x
  have hh := smooth_scale hg hu hpos
  have huz : (tangentBundle X).SmoothSectionAt 2 (u • z) x := hz.smul (hu.of_le le_top x)
  have h12 : (1 : ℕ∞) ≤ 2 := by decide
  have hz₁ := hz.of_le h12
  have hw := hw₂.of_le h12
  -- Both Hessians reduce to iterated derivatives along w then v.
  rw [hessian_apply hg huz hw, hessian_apply hh hz hw, hw0, zero_apply, map_zero, sub_zero,
    hn, zero_apply, sub_zero]

  -- Expand the inner derivative on the left using covariant_change.
  let f y := covariant (g') z y (w y)
  let wz y := g y (w y) (z y)
  let bz y := g y (b y) (z y)
  have he :
      (fun y => covariant g (u • z) y (w y)) =ᶠ[𝓝 x]
        u • f + (wz • b - bz • w) :=
    (hz₁.eventually (regular_tangentBundle X x)).mono fun _ hy => covariant_change hg hu hpos hy _

  have hf : (tangentBundle X).SmoothSectionAt 1 f x :=
    (((hh.of_le le_top x).smoothConnectionAt_leviCivita 1).covariantDerivative
      (regular_tangentBundle X x) hz).clm_apply hw
  have hf0 : f x = 0 := by unfold f; rw [hn, zero_apply]
  have hb : (tangentBundle X).SmoothSectionAt 1 b x := (hu.of_le le_top x).gradient hg₁
  have hwz : SmoothAt 1 wz x := Bundle.smoothSectionWithin_one.mp
    ((hg₁.smoothSectionAt.clm_apply hw).clm_apply hz₁)
  have hbz : SmoothAt 1 bz x := Bundle.smoothSectionWithin_one.mp
    ((hg₁.smoothSectionAt.clm_apply hb).clm_apply hz₁)

  -- Differentiate the expansion. covariant_change applies again to the first term.
  rw [covariant_linear_combination (f := u • f) (p := wz • b) (q := bz • w)
        (hf.smul (hu.of_le le_top x)) (hb.smul hwz) (hw.smul hbz) he,
    covariant_change hg hu hpos hf, hf0, map_zero, map_zero, zero_smul, zero_smul,
    sub_zero, add_zero, add_sub_cancel_left,
    covariant_smul hwz hb, covariant_smul hbz hw]
  unfold wz bz
  unfold covariant at hw0 ⊢
  rw [hg₁.diff_pairing hw hz₁, hg₁.diff_pairing hb hz₁,
    hw0, zero_apply, smul_zero, map_zero, zero_apply, zero_add, zero_add]

/-! ## Curvature -/

private def curvatureCorrection (g : Riemannian X) (u : X → ℝ) (x : X) (v : E) : ℝ :=
  let p := gradient g u
  g x (covariant g p x v) v
    + (u x)⁻¹ * (g x (p x) (p x) / 2 - 2 * (g x v (p x)) ^ 2)

-- On g-orthonormal v,w. Use g itself (not the new metric) to pair.
private lemma sectional_change (v w : E)
    (hv : g x v v = 1) (hw : g x w w = 1) (hvw : g x v w = 0) :
    u x * (g x (g.curvature x v w w) v - g x ((g').curvature x v w w) v)
      = curvatureCorrection g u x v + curvatureCorrection g u x w := by
  obtain ⟨z, hzx, hz, hn⟩ := exists_normal_extension (g') x w
  have dz (i : E) :
      covariant g z x i =
        (u x)⁻¹ • (g x i w • b x - g x (b x) w • i - g x (b x) i • w) := by
    rw [← inv_smul_smul₀ (hpos x).ne' (covariant g z x i), covariant_difference hg hu hpos, hn, hzx,
      zero_apply, smul_zero, zero_add]

  -- Alternated Hessian difference.
  let J (i j : E) := hessian g (u • z) x i j - u x • hessian (g') z x i j
  calc
    _ = g x (J v w - J w v) v := by
      have huz : (tangentBundle X).SmoothSectionAt 2 (u • z) x := hz.smul (hu.of_le le_top x)
      unfold J
      rw [sub_sub_sub_comm, ← smul_sub, hessian_commutator hg huz,
        hessian_commutator (smooth_scale hg hu hpos) hz, show (u • z) x = u x • z x from rfl, hzx,
        map_smul, ← smul_sub, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul]
    _ = _ := by
      have sy := (hg.isGram x).symm
      simp only [J, hessian_change hg hu hpos hz hn, dz, hzx, map_add, map_sub, map_smul,
        add_apply, sub_apply, smul_apply, smul_eq_mul, hv, hw, sy w v, hvw,
        sy (b x) v, sy (b x) w, curvatureCorrection]
      ring

/-! ## Summation -/

omit hpos in
private lemma sum_curvatureCorrection
    {e : Fin 4 → E} (he : IsGramFrame (g x) e) :
    (∑ i, curvatureCorrection g u x (e i)) = laplacian g u x := by
  -- Trace of the covariant derivative of the gradient.
  have tr :
      (∑ i, g x (covariant g b x (e i)) (e i)) = laplacian g u x := by
    rw [← divergence_gradient (hg.of_le le_top x) (hu.of_le le_top x),
      divergence, divergenceWithin, ← he.isGram.trace_comp, he.trace]
    rfl
  -- Remaining terms cancel in dimension four.
  simp only [curvatureCorrection, Finset.sum_add_distrib, tr, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, he.sum_sq]
  push_cast
  ring

omit hg hu [RegularModel X ⊤] in
-- Trace the new curvature using a g-frame too.
private lemma rescaled_scalar_sum {e : Fin 4 → E} (he : IsGramFrame (g x) e) :
    (u x) ^ 2 * (g').scalar x =
      ∑ i, ∑ j, g x ((g').curvature x (e i) (e j) (e j)) (e i) := by
  have f : (g') x = (u x) ^ 2 • g x := rfl
  have hp := pow_pos (hpos x) 2
  rw [Riemannian.scalar, Riemannian.scalarWithin, f, he.isGram.trace_scaled hp,
    smul_eq_mul, mul_inv_cancel_left₀ hp.ne', he.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Riemannian.ricciWithin_apply, f, he.isGram.trace_scaled hp, he.trace, smul_apply,
    map_smul, smul_inv_smul₀ hp.ne', map_sum, sum_apply]

omit hg hu hpos [RegularModel X ⊤] in
private lemma curvature_diag (g : Riemannian X) (x : X) (v : E) :
    g.curvature x v v v = 0 := by
  have h := DFunLike.congr_fun (g.curvature_swap x v v) v
  have hm : (2 : ℝ) • g.curvature x v v v = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp h
  exact (smul_eq_zero.mp hm).resolve_left (by norm_num)

private lemma scalar_change (hr : Module.finrank ℝ E = 4) (x : X) :
    u x * (g.scalar x - (u x) ^ 2 * (g').scalar x) = 6 * laplacian g u x := by
  have exists_frame := (hg.isGram x).exists_frame
  rw [hr] at exists_frame
  obtain ⟨e, he⟩ := exists_frame
  have hn : Module.finrank ℝ E = Fintype.card (Fin 4) := by rw [Fintype.card_fin, hr]

  -- Sum the sectional identity over the off-diagonal (diagonal gives zero).
  calc
    _ = ∑ i, ∑ j, (curvatureCorrection g u x (e i) + curvatureCorrection g u x (e j)
          - if i = j then 2 * curvatureCorrection g u x (e i) else 0) := by
      rw [Riemannian.scalar_eq_sum he, rescaled_scalar_sum hpos he]
      simp only [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hij : i = j
      · subst j
        rw [curvature_diag, curvature_diag, ite_eq_left rfl, two_mul, sub_self,
          mul_zero, sub_self]
      · rw [ite_eq_right hij, sub_zero]
        exact sectional_change hg hu hpos _ _
          (he.diagonal_basis hn _) (he.diagonal_basis hn _)
          ((he.pair_basis hn i j).trans (ite_eq_right hij))
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum,
        sum_curvatureCorrection hg hu he]
      push_cast
      ring

end Rescaling
end

/-- Scalar curvature of the conformally changed metric. -/
public lemma scale_scalar
    {X : Type*} [TopologicalSpace X] [Space X] [Model X E4] [RegularModel X ⊤]
    {g : Riemannian X} {u : X → ℝ}
    (hg : g.SmoothMetric ⊤) (hu : Smooth ⊤ u) (hpos : ∀ x, 0 < u x) (x : X) :
    (scale g u).scalar x * u x ^ 3 = -6 * laplacian g u x + g.scalar x * u x := by
  rw [neg_mul, ← Rescaling.scalar_change hg hu hpos E4.finrank]
  ring

end Yamabe.Conformal

end

end OAI
