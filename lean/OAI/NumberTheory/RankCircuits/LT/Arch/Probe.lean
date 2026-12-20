module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Tune
public import OAI.NumberTheory.RankCircuits.LT.Arch.Theatre

/-!
# Testing at a radial value
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch

variable {𝕜 : Type} [RCLike 𝕜]

lemma radial_floor {g : GL2 𝕜} (hg : g ∈ pos 𝕜) : 2 ≤ radial g := by
  obtain ⟨z,t,u,k,hk,rfl⟩ := exists_tri_rots hg
  rw [radial_mul_orth _ hk.1, radial_tri]
  exact le_add_of_le_of_nonneg (by linarith [Real.one_le_cosh (t / dim 𝕜)]) (by positivity)

/-- A tube lemma for neighborhoods on the zero-depth slice. -/
lemma slab_tube [Components 𝕜] (y : ℝ) (P : GL2 𝕜 → Prop)
    (h : ∀ g ∈ pos 𝕜, depth g = 0 → radial g = y → ∀ᶠ x in 𝓝 g, P x) :
    ∀ᶠ a in 𝓝 y, ∀ g ∈ pos 𝕜, depth g = 0 → radial g = a → P g := by
  let U := interior {g | P g}
  let K := ({g : GL2 𝕜 | radial g ≤ y+1 ∧ |depth g| ≤ 0} ∩ (pos 𝕜)) ∩ Uᶜ
  have hK : IsCompact K :=
    ((compact_slab _ _).inter_right Components.clopen_pos.1).inter_right
      isOpen_interior.isClosed_compl
  have ny : y ∉ radial '' K := by
    rintro ⟨g,⟨⟨⟨_,hd⟩,hp⟩,hn⟩,hr⟩
    exact hn (mem_interior_iff_mem_nhds.mpr (h g hp (by simpa using hd) hr))
  filter_upwards [(hK.image radial_continuous).isClosed.isOpen_compl.mem_nhds ny,
    eventually_lt_nhds (show y < y+1 by linarith)] with a ha hy g hp hd hr
  have : g ∈ U := by
    by_contra hn
    exact ha ⟨g,⟨⟨⟨by rw [hr]; exact hy.le, by simp [hd]⟩,hp⟩,hn⟩,hr⟩
  exact interior_subset this

lemma tri_tube [Components 𝕜] (P : ℝ × 𝕜 → Prop)
    (h : ∀ᶠ p in 𝓝 (0,0), P p) :
    ∀ᶠ a in 𝓝 (2:ℝ), ∀ z t u, radial (tri z t u) = a → P (t,u) := by
  let q := fun g : GL2 𝕜 ↦ ((coords g).1.2, (coords g).2)
  have b : ∀ g ∈ pos 𝕜, depth g = 0 → radial g = 2 → ∀ᶠ x in 𝓝 g, P (q x) := by
    intro g hg hd hr
    obtain ⟨k,hk,l,hl,e⟩ := kak (one_mem _) hg
      (by rw [hr, radial_one]) (by rw [hd, depth_orth (one_mem _)])
    have ho : g ∈ orth 𝕜 := by rw [e,mul_one]; exact mul_mem hk.1 hl.1
    have hz : q g = (0,0) := by
      rw [show q g = q (tri 0 0 0 * g) by rw [tri_zero, one_mul]]
      simp only [q, coords_mul_orth _ ho, coords_tri]
    have c : Continuous q := continuous_coords.fst.snd.prodMk continuous_coords.snd
    rw [← hz] at h
    exact (c.tendsto g).eventually h
  filter_upwards [slab_tube 2 (fun x ↦ P (q x)) b] with a ha z t u e
  have l := ha (tri 0 t u) (tri_pos ..) (depth_tri ..) (by simpa only [radial_tri] using e)
  simpa only [q, coords_tri] using l

variable [MeasureSpace 𝕜]

/-- A type with sufficiently many nonnegative radial profiles. -/
def Shade.Rich (q : Shade 𝕜) : Prop :=
  ∀ (p : Profile), 0 ≤ p.val → ∀ y, 2 ≤ y → 0 < p y →
    ∃ (h : Knob) (a : ℝ), 0 < h.curve 0 ∧ 0 < a ∧ q.profile h = p.scale a

lemma night_rich : night.Rich := fun p ↦ p.exists_odd_knob

lemma sphere_rich : sphere.Rich := fun p ↦ p.exists_complex_knob

variable [BorelSpace 𝕜] [Components 𝕜] [Measure.IsAddHaarMeasure (volume (α := 𝕜))]

lemma Shade.Rich.probe {q : Shade 𝕜} (r : q.Rich)
    (F : GL2 𝕜 → ℂ) (hc : Continuous F) (hF : ∀ h, (q.out h F).re = 0)
    (y : ℝ) (hy : 2 ≤ y)
    (hn : ∀ᶠ v in 𝓝 y, ∀ g ∈ pos 𝕜, radial g = v → 0 ≤ (q.α g * F g).re) :
    ∀ᶠ v in 𝓝 y, ∀ g, depth g = 0 → radial g = v → (q.α g * F g).re = 0 := by
  obtain ⟨p,pn,py,ps⟩ := Profile.exists_profile_nhds y hn
  obtain ⟨h,a,h0,ha,e⟩ := r p pn y hy py
  let c := iwaFactor (𝕜 := 𝕜)
  have cpos : 0 < c := iwa.1
  let f := fun g ↦ (c:ℂ)⁻¹ * q.kernel h g * F g
  have i : Integrable f Measure.haar := (q.density h).integrable_mul hc
  have z : (∫ g, (f g).re ∂Measure.haar) = 0 := by
    specialize hF h
    rw [(q.density h).eval hc] at hF
    exact (integral_re i).trans hF
  have form (g) : (f g).re = (c⁻¹ * h.curve (depth g) * (a * p (radial g))) *
      (q.α g * F g).re := by
    have h : f g = ((c⁻¹ * h.curve (depth g) * (a * p (radial g)) : ℝ) : ℂ) *
        (q.α g * F g) := by
      simp only [f, Shade.kernel, recipe, e, Profile.scale]
      push_cast; ring
    rw [h, Complex.re_ofReal_mul]
  have b (g) : 0 ≤ (f g).re := by
    by_cases hg : g ∈ pos 𝕜
    · rw [form]
      by_cases d : p (radial g) = 0
      · simp [d]
      have := h.curve_nonneg (depth g)
      have pn' : 0 ≤ p (radial g) := pn _
      exact mul_nonneg (by positivity) (ps _ d g hg rfl)
    · simp [f, q.kernel_zero h hg]
  filter_upwards [(isOpen_lt continuous_const p.smooth.continuous).mem_nhds py]
    with v hv g hd hr
  have l : (f g).re = 0 := by
    by_contra hn'
    have cts : Continuous (fun x ↦ (f x).re) := Complex.continuous_re.comp (by unfold f; fun_prop)
    exact (integral_pos_of_integrable_nonneg_nonzero cts i.re b hn').ne' z
  change 0 < p v at hv
  rw [form, hd, hr] at l
  exact (mul_eq_zero.mp l).resolve_left (by positivity)

end Arch
end OAI.NumberTheory.RankCircuits.LT
