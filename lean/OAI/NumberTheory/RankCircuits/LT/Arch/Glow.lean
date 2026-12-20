module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Probe
public import OAI.NumberTheory.RankCircuits.LT.Arch.Chorus

/-!
# Characterizing the matrix coefficient

The matrix coefficient has to be a multiple of `glow`. The candidate is
checked explicitly by an Abel calculation. All the uniqueness takes is
bi-equivariance and access to the rich test family.

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

lemma night_on {g : GL2 ℝ} (hg : g ∈ pos ℝ) : night.α g = spin g :=
  onPos_eq hg _

def glow (g : GL2 ℝ) : ℂ := 2 / night.α g

lemma glow_cont : Continuous glow := by
  rw [continuous_iff_continuousAt]
  intro g
  by_cases hg : g ∈ pos ℝ
  · exact continuousAt_const.div night.glossy.continuous.continuousAt (night.ne hg)
  · apply (continuousAt_const (y := (0 : ℂ))).congr_of_eventuallyEq
    filter_upwards [Components.clopen_pos.1.isOpen_compl.mem_nhds hg] with x hx
    simp [glow, night.zero hx]

private def half (h : Knob) (t : ℝ) : ℂ :=
  braid h t / (Real.cosh (t/2) : ℂ)

private lemma glow_tri (h : Knob) (k : rots ℝ) (z t : ℝ) :
    (∫ u, night.kernel h (tri z t u * (k:GL2 ℝ)) * glow (tri z t u * (k:GL2 ℝ))) =
      (h.curve z : ℂ) * half h t := by
  have i : Integrable (fun u => night.kernel h (tri z t u)) :=
    (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      ((night.kernel_compact h).comp_isClosedEmbedding (closed_tri z t))
  rw [half, ← mul_div_assoc, ← night.tri_integral, pair_neg i, ← integral_div]
  refine integral_congr_ae (.of_forall fun u => ?_)
  have pair : night.α (tri z t u) + night.α (tri z t (-u)) =
      2 * (Real.cosh (t/2) : ℂ) * 2 := by
    rw [night_on (tri_pos ..), night_on (tri_pos ..), ← spin_tri_pair z t u]
    ring
  have e : radial (tri z t (-u)) = radial (tri z t u) := by simp [radial_tri]
  have ne := night.ne (mul_mem (tri_pos z t u) k.2.2)
  have : (Real.cosh (t/2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  simp only [Shade.kernel, recipe, depth_mul, depth_orth k.2.1, depth_tri, add_zero,
    radial_mul_orth _ k.2.1, e, glow, smul_eq_mul]
  rw [← mul_add, pair]
  field_simp

private lemma integral_half (h : Knob) : (∫ t, half h t) = 1 := by
  have ne (t : ℝ) : (Real.cosh (t/2) : ℂ) ≠ 0 := by exact_mod_cast (Real.cosh_pos _).ne'
  have i : Integrable (half h) := by
    unfold half braid
    simp only [mul_div_assoc]
    have := h.curve_smooth.continuous
    exact (by fun_prop : Continuous _).integrable_of_hasCompactSupport
      ((h.curve_compact.comp_left Complex.ofReal_zero).mul_right)
  rw [pair_neg i, ← Complex.ofReal_one, ← h.curve_one, ← integral_complex_ofReal]
  refine integral_congr_ae (.of_forall fun t => ?_)
  simp only [half, braid, neg_div, neg_neg, Real.cosh_neg, h.curve_even t, smul_eq_mul]
  have := ne t
  field_simp
  rw [Real.cosh_eq]
  push_cast; ring

lemma glow_eval (h : Knob) : night.out h glow = 1 := by
  have step (k : rots ℝ) (z t) :
      (∫ u, night.kernel h (tri z t u * (k:GL2 ℝ)⁻¹) * glow (tri z t u * (k:GL2 ℝ)⁻¹)) =
        (h.curve z : ℂ) * half h t := glow_tri h k⁻¹ z t
  rw [night.eval h glow_cont]
  simp [Shade.showAt, step, integral_const_mul, integral_half,
    integral_complex_ofReal, h.curve_one]

lemma trim {g : GL2 ℝ} (hg : g ∈ pos ℝ) (D : ℝ) :
    ∃ m ∈ pos ℝ, depth m = D ∧ radial m = radial g ∧
      night.α m = night.α g ∧ ∃ s, m = scalar (ray ℝ s) * g := by
  obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hg
  let l : rots ℝ := ⟨k,hk⟩
  refine ⟨tri D t u * l, mul_mem (tri_pos ..) hk.2, ?_, ?_, ?_, D-z, ?_⟩
  · rw [depth_mul, depth_tri, depth_orth l.2.1, add_zero]
  · rw [radial_mul_orth _ l.2.1, radial_mul_orth _ hk.1, radial_tri, radial_tri]
  · rw [night.right, night.right _ l, night_on (tri_pos ..), night_on (tri_pos ..)]
    congr 1
    simp only [spin, tri_a, tri_b, tri_c, tri_d, sqrt_det_tri, val_real_ray,
      sub_eq_add_neg, Real.exp_add]
    simp only [Complex.ofReal_mul, Complex.ofReal_zero]
    have : (Real.exp D : ℂ) ≠ 0 := by simp
    have : (Real.exp z : ℂ) ≠ 0 := by simp
    field_simp
    ring
  · rw [← mul_assoc, scalar_mul_tri, sub_add_cancel]

lemma radial_zero {f : GL2 ℝ → ℂ} (cf : Continuous f)
    (hf : ∀ h, night.out h f = 0)
    (rad : ∀ x ∈ pos ℝ, ∀ y ∈ pos ℝ, radial x = radial y →
      night.α x * f x = night.α y * f y)
    {g : GL2 ℝ} (hg : g ∈ pos ℝ) : f g = 0 := by
  by_contra h
  let c := (night.α g * f g)⁻¹
  let v x := c * f x
  have vr x (hx : x ∈ pos ℝ) y (hy : y ∈ pos ℝ) (e : radial x = radial y) :
      night.α x * v x = night.α y * v y := by
    unfold v
    rw [mul_left_comm, rad x hx y hy e, mul_left_comm]
  have vg : night.α g * v g = 1 := by
    unfold v
    rw [mul_left_comm]
    exact inv_mul_cancel₀ (mul_ne_zero (night.ne hg) h)
  have s := slab_tube (radial g) (fun x => 0 < (night.α x * v x).re) (by
    intro x hx _ e
    exact (isOpen_lt continuous_const (Complex.continuous_re.comp
      (night.glossy.continuous.mul (continuous_const.mul cf)))).mem_nhds
        (show 0 < (night.α x * v x).re from by rw [vr x hx g hg e, vg]; simp))
  have z := night_rich.probe v (continuous_const.mul cf) (fun h => by
      rw [show night.out h v = c * night.out h f from Amp.eval_left _ c cf, hf]; simp)
    (radial g) (radial_floor hg) (by
      filter_upwards [s] with a ha x hx e
      obtain ⟨y,hy,d,r,_⟩ := trim hx 0
      rw [vr x hx y hy r.symm]
      exact (ha y hy d (r.trans e)).le)
  obtain ⟨y,hy,d,r,_⟩ := trim hg 0
  exact (s.self_of_nhds y hy d r).ne' (z.self_of_nhds y d r)

lemma characterize {W : GL2 ℝ → ℂ} (cw : Continuous W) (N : ℂ)
    (center : ∀ z x, W (scalar (ray ℝ z) * x) = W x)
    (left : ∀ (k : rots ℝ) x, W ((k:GL2 ℝ) * x) = night.χ k * W x)
    (right : ∀ (k : rots ℝ) x, W (x * (k:GL2 ℝ)) = night.χ k * W x)
    (eval : ∀ h, night.out h W = N)
    {g : GL2 ℝ} (hg : g ∈ pos ℝ) :
    W g = N * glow g := by
  apply sub_eq_zero.mp
  have c : Continuous (fun g => N * glow g) := continuous_const.mul glow_cont
  have b : Continuous (fun g => W g - N * glow g) := cw.sub c
  refine radial_zero b (fun h => by
    rw [Amp.eval_sub _ cw c, eval,
      Amp.eval_left _ _ glow_cont, glow_eval, mul_one, sub_self]) ?_ hg
  intro x hx y hy e
  simp only [mul_sub, glow]
  congr 1
  · obtain ⟨m,hm,d,r,n,z,q⟩ := trim hx (depth y)
    rw [← n, ← show W m = W x from by rw [q,center]]
    obtain ⟨k,hk,l,hl,mly⟩ := kak hm hy (r.trans e) d
    rw [mly, night.right _ ⟨l,hl⟩, night.left' ⟨k,hk⟩, right ⟨l,hl⟩, left ⟨k,hk⟩]
    have := night.χ_ne ⟨k,hk⟩
    have := night.χ_ne ⟨l,hl⟩
    field_simp
  · have := night.ne hx
    have := night.ne hy
    field_simp

end Arch
end OAI.NumberTheory.RankCircuits.LT
