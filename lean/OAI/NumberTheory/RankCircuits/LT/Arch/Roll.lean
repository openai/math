module

public import OAI.NumberTheory.RankCircuits.LT.Arch.Shade
public import OAI.NumberTheory.RankCircuits.LT.Arch.Iwasawa
public import OAI.NumberTheory.RankCircuits.LT.Amp.Smooth

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT

open MeasureTheory Set Filter Topology
open scoped ContDiff ComplexConjugate
open XL.Auto GL2

namespace Arch
variable {𝕜 : Type} [RCLike 𝕜] [MeasureSpace 𝕜]

variable [Components 𝕜]

open scoped Pointwise

omit [MeasureSpace 𝕜] [Components 𝕜] in
theorem Glossy.rough {A : Amp (GL2 𝕜)} {f : GL2 𝕜 → ℂ}
    (hf : Glossy f) (d : A.Has f) : A.Rough id := by
  obtain ⟨U,hU,nU⟩ := exists_compact_mem_nhds (1:GL2 𝕜)
  let K := tsupport f ∪ U * tsupport f
  have hK : IsCompact K := d.compact.union (hU.mul d.compact)
  obtain ⟨C,hC,b⟩ := hf.estimate hK
  refine ⟨Measure.haar.real K * C, by positivity, K,hK,?_⟩
  filter_upwards [nU,b] with u hu e
  have z (x) (hx : x ∉ K) : f (u⁻¹*x) - f x = 0 := by
    rw [image_eq_zero_of_notMem_tsupport (x := x) (fun h ↦ hx (Or.inl h)),
      sub_zero]
    exact image_eq_zero_of_notMem_tsupport (fun h ↦ hx (Or.inr (by simpa using mul_mem_mul hu h)))
  refine (((d.point_mul u).sub d).bound).mono ?_ (fun x hx ↦ Classical.byContradiction fun hn ↦ hx (z x hn))
  have hi := ((d.point_mul u).sub d).integrable.norm.integrableOn (s := K)
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := K), mul_assoc]
  · rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hi (integrableOn_const hK.measure_lt_top.ne) hK.measurableSet e
  · exact fun x hx ↦ norm_eq_zero.mpr (z x hx)

namespace Shade
variable (s : Shade 𝕜) (h : Knob)

/-- The amplitude of a knob in a single type. -/
def out : Amp (GL2 𝕜) :=
  (iwaFactor (𝕜 := 𝕜) : ℂ)⁻¹ • Amp.test (s.kernel h)

lemma density : (s.out h).Has (fun g ↦ (iwaFactor (𝕜 := 𝕜) : ℂ)⁻¹ * s.kernel h g) :=
  (Amp.has_test (s.kernel_cont h) (s.kernel_compact h)).smul _

lemma within : (s.out h).Within (pos 𝕜) :=
  (s.density h).within.mono <| fun g hg ↦ by
    by_contra hn
    exact hg (by simp [s.kernel_zero h hn])

lemma rough : (s.out h).Rough id :=
  ((s.kernel_glossy h).rough
    (Amp.has_test (s.kernel_cont h) (s.kernel_compact h))).smul _

lemma point_out (k : rots 𝕜) :
    Amp.point (k:GL2 𝕜) * s.out h = s.χ k • s.out h := by
  symm
  apply ((s.density h).smul (s.χ k)).eq
  convert (s.density h).point_mul k using 1
  funext x
  rw [s.kernel_left]; ring

end Shade

def conjG : GL2 ℂ →* GL2 ℂ := GL2.map (starRingEnd ℂ)

@[fun_prop] lemma continuous_conjG : Continuous conjG := GL2.continuous_map (by fun_prop)

lemma conjG_involutive : Function.Involutive conjG := by
  intro g; ext <;> simp [conjG]

lemma kernel_conjG (h : Knob) (g : GL2 ℂ) :
    sphere.kernel h (conjG g) = sphere.kernel h g := by
  simp [Shade.kernel, recipe, depth, radial, conjG, sphere]

end Arch

namespace Knob
open Arch

variable (h : Knob)

/-- Complex spherical amplitude. -/
def complex : Amp (GL2 ℂ) := sphere.out h

/-- Real amplitude, supported in the positive component: sum of a
spherical term and a weight-one term. -/
def real : Amp (GL2 ℝ) := day.out h + night.out h

lemma smooth_complex : h.complex.Smooth := (sphere.density h).smooth

lemma smooth_real : h.real.Smooth :=
  (day.density h).smooth.add (night.density h).smooth

lemma within_real : h.real.Within (pos ℝ) := (day.within h).add (night.within h)

lemma rough_complex : h.complex.Rough id := sphere.rough h

lemma rough_real : h.real.Rough id := (day.rough h).add (night.rough h)

lemma point_complex {k : GL2 ℂ} (hk : k ∈ orth ℂ) :
    Amp.point k * h.complex = h.complex := by
  simpa [complex] using sphere.point_out h ⟨k, hk, mem_pos_complex k⟩

lemma push_conjG : h.complex.push conjG = h.complex := by
  have d := sphere.density h
  have e := d.push_map continuous_conjG d.cont d.compact (fun x ↦ by rw [kernel_conjG])
  rw [haar_map_involution _ continuous_conjG conjG_involutive (map_mul _)] at e
  exact e.eq d

end Knob
end OAI.NumberTheory.RankCircuits.LT
