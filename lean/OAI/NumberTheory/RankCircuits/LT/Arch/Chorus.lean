module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Roll
public import OAI.NumberTheory.RankCircuits.LT.Arch.Abel

/-!
# The archimedean spherical algebra
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]

open Amp

section

variable [Components 𝕜] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant]

omit [MeasureSpace 𝕜] [Components 𝕜] in
lemma haar_snap :
    (Measure.haar (G := GL2 𝕜)).map snap = Measure.haar := by
  conv_lhs => rw [← Measure.map_inv_eq_self Measure.haar,
    Measure.map_map snap_continuous.measurable (by fun_prop)]
  apply haar_map_involution _ (snap_continuous.comp continuous_inv)
  · intro g
    simp only [Function.comp_apply, snap_inv, inv_inv]
    exact snap_involutive _
  · intro g h
    simp only [Function.comp_apply, mul_inv_rev, snap_mul]

omit [MeasureSpace 𝕜] [Components 𝕜] [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant] in
lemma snap_mul_amp (A B : Amp (GL2 𝕜)) :
    (A * B).push snap = B.push snap * A.push snap := by
  have c := snap_continuous (𝕜 := 𝕜)
  ext f hf
  rw [push_apply _ c hf, mul_apply _ _ (by fun_prop), mul_apply _ _ hf,
    A.swap B (by fun_prop), push_apply _ c (by fun_prop)]
  refine congrArg _ (funext fun y ↦ ?_)
  rw [push_apply _ c (by fun_prop)]
  simp only [snap_mul]

namespace Shade
variable (s : Shade 𝕜) (h : Knob)

lemma snap_amp {A : Amp (GL2 𝕜)} (smooth : A.Smooth) (withinPos : A.Within (pos 𝕜))
    (l : ∀ k : rots 𝕜, point (k:GL2 𝕜) * A = s.χ k • A)
    (r : ∀ k : rots 𝕜, A * point (k:GL2 𝕜) = s.χ k • A) :
    A.push snap = A := by
  obtain ⟨φ,d⟩ := smooth
  have z (g : GL2 𝕜) (hg : g ∉ pos 𝕜) : φ g = 0 := by
    by_contra hn
    exact hg (d.support_subset withinPos Components.clopen_pos.1 hn)
  have e (g : GL2 𝕜) : φ (snap g) = φ g := by
    by_cases hg : g ∈ pos 𝕜
    · refine s.snap_eq ?_ ?_ hg
      · intro k x
        have e := d.point_mul k
        rw [l k] at e
        exact congrFun (e.unique (d.smul _)) x
      · intro k x
        have e := d.mul_point k
        rw [r k] at e
        exact congrFun (e.unique (d.smul _)) x
    · have : snap g ∉ pos 𝕜 := fun hn ↦ hg (snap_pos hn)
      rw [z g hg, z _ this]
  have o := d.push_map snap_continuous d.cont d.compact e
  rw [haar_snap] at o
  exact o.eq d

lemma star_out : star (s.out h) = s.out h := by
  have d := s.density h
  apply d.star.eq
  simpa [s.kernel_inv] using d

lemma out_point (k : rots 𝕜) :
    s.out h * point (k:GL2 𝕜) = s.χ k • s.out h := by
  have e := congrArg star (s.point_out h k⁻¹)
  simpa [star_smul, s.star_out, s.conj_χ, s.χ_inv] using e

lemma snap_out : (s.out h).push snap = s.out h :=
  s.snap_amp (s.density h).smooth (s.within h) (s.point_out h) (s.out_point h)

lemma commute (h' : Knob) : Commute (s.out h) (s.out h') := by
  have w : (s.out h * s.out h').Within (pos 𝕜) :=
    ((s.within h).mul (s.within h')).mono (by
      rintro _ ⟨a,ha,b,hb,rfl⟩; exact (pos 𝕜).mul_mem ha hb)
  unfold Commute SemiconjBy
  rw [← s.snap_amp ((s.density h').smooth.mul_left (s.out h)) w]
  · rw [snap_mul_amp, s.snap_out, s.snap_out]
  · intro k; rw [← mul_assoc, s.point_out, smul_mul_assoc]
  · intro k; rw [mul_assoc, s.out_point, mul_smul_comm]

lemma orthogonal (s' : Shade 𝕜) (h' : Knob) {k} (e : s.χ k ≠ s'.χ k) :
    s.out h * s'.out h' = 0 := by
  by_contra hn
  have b := mul_assoc (s.out h) (point (k:GL2 𝕜)) (s'.out h')
  rw [s.out_point, s'.point_out, smul_mul_assoc, mul_smul_comm] at b
  exact e (smul_left_injective ℂ hn b)

lemma orthogonal_apply {k : rots 𝕜} {c : ℂ} {f : GL2 𝕜 → ℂ} (hf : Continuous f)
    (hc : ∀ g, f (g*(k:GL2 𝕜)) = c * f g) (e : s.χ k ≠ c) :
    s.out h f = 0 := by
  have b := mul_point_apply (s.out h) (k:GL2 𝕜) hf
  rw [s.out_point, Amp.smul_apply, funext hc, eval_left _ _ hf] at b
  by_contra hn
  exact e (mul_right_cancel₀ hn b)

omit [(Measure.haar (G := GL2 𝕜)).IsMulRightInvariant] in
lemma act_rotate (k : rots 𝕜) {f : GL2 𝕜 → ℂ} (hf : Continuous f) (g : GL2 𝕜) :
    (s.out h).act f (g*k) = s.χ k * (s.out h).act f g := by
  rw [← point_act _ ((s.out h).continuous_act hf), ← mul_act _ _ hf, s.point_out]
  rfl

variable [BorelSpace 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

lemma eval {f : GL2 𝕜 → ℂ} (hf : Continuous f) :
    s.out h f = s.showAt h f := by
  have nz : (iwaFactor (𝕜 := 𝕜) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr iwa.1.ne'
  rw [(s.density h).eval hf]
  simp only [mul_assoc]
  rw [integral_const_mul, iwa.2 (fun x ↦ s.kernel h x * f x) (by fun_prop) (s.kernel_compact h).mul_right,
    inv_mul_cancel_left₀ nz]
  · rfl
  · exact fun g hg ↦ by rw [s.kernel_zero h hg, zero_mul]

lemma act_fixed {f : GL2 𝕜 → ℂ} (hf : Continuous f)
    (hp : ∀ (k : rots 𝕜) z t u,
      f (tri z t u * (k:GL2 𝕜)) = (Real.exp (t/2) : ℂ) * s.χ k)
    {g : GL2 𝕜} (hg : g ∈ pos 𝕜) :
    (s.out h).act f g = f g := by
  obtain ⟨z,t,u,l,hl,rfl⟩ := exists_tri_rots hg
  have b : (s.out h).act f (tri z t u) = Real.exp (t/2) := by
    rw [act, s.eval h (by fun_prop)]
    refine s.show_fixed h _ ?_
    intro k z' t' u'
    rw [← mul_assoc, tri_mul, hp, add_div, Real.exp_add, Complex.ofReal_mul]
    ring
  let k : rots 𝕜 := ⟨l,hl⟩
  change (s.out h).act f (_ * k) = f (_ * (k:GL2 𝕜))
  rw [s.act_rotate h k hf, b, hp, mul_comm]

end Shade
end
end Arch
end OAI.NumberTheory.RankCircuits.LT
