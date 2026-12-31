module

public import OAI.NumberTheory.Langlands.Profile.Weight
public import OAI.Analysis.Langlands.ConvApprox

/-! Convolution of profiles. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Analysis.Langlands
open _root_.MeasureTheory Function Filter Set TimeGroup TopologicalSpace
open scoped Pointwise NNReal Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [CompactSpace G] [SecondCountableTopology G]

/-- Convolution of profiles. -/
def convolve (f g : Profile G) : Profile G :=
  ⟨_, f.isSignal.mulConv g.isSignal, mulConv_nonneg (kappa G) f.nonneg g.nonneg⟩

variable (f g h : Profile G) (x : TimeGroup G)

theorem coe_convolve : (f.convolve g).toFun = mulConv (kappa G) f g := rfl

theorem convolve_apply : f.convolve g x = ∫ y, f y * g (y⁻¹ * x) ∂kappa G := rfl

theorem convolve_apply' : f.convolve g x = ∫ y, f (x * y⁻¹) * g y ∂kappa G :=
  mulConv_eq_swap ..

theorem support_convolve : support (f.convolve g) ⊆ support f * support g :=
  support_mulConv ..

theorem continuous_convolve : Continuous (f.convolve g) :=
  f.isSignal.continuous_mulConv g.isSignal

theorem jordan_convolve : (f.convolve g).Jordan :=
  .of_forall fun _ ↦ (continuous_convolve f g).continuousAt

@[simp] theorem zero_convolve : convolve 0 f = 0 :=
  coe_injective (zero_mulConv ..)

@[simp] theorem convolve_zero : f.convolve 0 = 0 :=
  coe_injective (mulConv_zero ..)

theorem convolve_assoc : (f.convolve g).convolve h = f.convolve (g.convolve h) :=
  coe_injective (mulConv_assoc f.isSignal g.isSignal h.isSignal)

theorem add_convolve : (f + g).convolve h = f.convolve h + g.convolve h :=
  coe_injective (add_mulConv f.isSignal g.isSignal h.isSignal)

theorem convolve_add : f.convolve (g + h) = f.convolve g + f.convolve h :=
  coe_injective (mulConv_add f.isSignal g.isSignal h.isSignal)

theorem smul_convolve (c : ℝ≥0) : (c • f).convolve g = c • f.convolve g :=
  coe_injective (smul_mulConv (kappa G) (c : ℝ) f g)

theorem convolve_smul (c : ℝ≥0) : f.convolve (c • g) = c • f.convolve g :=
  coe_injective (mulConv_smul (kappa G) f (c : ℝ) g)

theorem convolve_mono {f g f' g' : Profile G} (hf : f ≤ f') (hg : g ≤ g') :
    f.convolve g ≤ f'.convolve g' :=
  mulConv_mono f.isSignal g.isSignal f'.isSignal g'.isSignal f.nonneg g.nonneg hf hg

theorem check_convolve : (f.convolve g).check = g.check.convolve f.check :=
  ext fun _ ↦ mulConv_inv ..

theorem left_convolve : (f.convolve g).left x = (f.left x).convolve g :=
  ext fun _ ↦ mulConv_mul_left ..

theorem right_convolve : (f.convolve g).right x = f.convolve (g.right x) :=
  ext fun _ ↦ mulConv_mul_right ..

theorem weight_convolve (s : ℝ) :
    (f.convolve g).weight s = (f.weight s).convolve (g.weight s) := by
  ext x
  rw [weight_apply, convolve_apply, convolve_apply, ← integral_const_mul]
  congr 1
  ext y
  have hy : s * x.1.toAdd = s * y.1.toAdd + s * (y⁻¹ * x).1.toAdd := by
    change _ = _ + s * (-y.1.toAdd + x.1.toAdd)
    ring
  rw [weight_apply, weight_apply, hy, Real.exp_add]
  ring

theorem signal_convolve : (f.convolve g).signal = f.signal.convolve g.signal :=
  weight_convolve ..

theorem profile_convolve : (f.convolve g).profile = f.profile.convolve g.profile :=
  weight_convolve ..

@[simp] theorem mass_convolve : (f.convolve g).mass = f.mass * g.mass :=
  integral_mulConv f.isSignal g.isSignal

@[simp] theorem moment_convolve : (f.convolve g).moment = f.moment * g.moment := by
  simp only [moment_eq_mass_weight, weight_convolve, mass_convolve]

theorem dist_convolve_left :
    dist (f.convolve h) (g.convolve h) ≤ dist f g * h.mass := by
  have hi := integral_norm_mulConv_le (μ := kappa G) (f.isSignal.sub g.isSignal) h.isSignal
  rw [sub_mulConv f.isSignal g.isSignal h.isSignal] at hi
  simpa only [dist_eq, coe_convolve, mass, Pi.sub_apply, norm_apply] using hi

theorem dist_convolve_right :
    dist (f.convolve g) (f.convolve h) ≤ f.mass * dist g h := by
  have hi := integral_norm_mulConv_le (μ := kappa G) f.isSignal (g.isSignal.sub h.isSignal)
  rw [mulConv_sub f.isSignal g.isSignal h.isSignal] at hi
  simpa only [dist_eq, coe_convolve, mass, Pi.sub_apply, norm_apply] using hi

@[fun_prop]
theorem continuous_convolve_map :
    Continuous fun p : Profile G × Profile G ↦ p.1.convolve p.2 := by
  rw [continuous_iff_continuousAt]
  intro p
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have h : Continuous fun q : Profile G × Profile G ↦
      dist q.1 p.1 * q.2.mass + p.1.mass * dist q.2 p.2 := by fun_prop
  have ht := h.tendsto p
  simp only [dist_self, zero_mul, mul_zero, zero_add] at ht
  exact squeeze_zero (fun _ ↦ dist_nonneg) (fun q ↦
    (dist_triangle _ (p.1.convolve q.2) _).trans (add_le_add
      (dist_convolve_left ..) (dist_convolve_right ..))) ht

theorem exists_nhds_convolve_dist_le {ε : ℝ} (hε : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∀ g : Profile G, g.mass = 1 → support g ⊆ U →
      dist (g.convolve f) f ≤ ε ∧ dist (f.convolve g) f ≤ ε := by
  obtain ⟨U, hU, hu⟩ := exists_nhds_one_integral_norm_mulConv_sub_le_left
    (μ := kappa G) f.isSignal hε
  obtain ⟨V, hV, hv⟩ := exists_nhds_one_integral_norm_mulConv_sub_le_right
    (μ := kappa G) f.isSignal hε
  refine ⟨_, inter_mem hU hV, fun g hg hs ↦ ?_⟩
  rw [dist_eq, dist_eq]
  exact ⟨hu _ g.isSignal g.nonneg hg (hs.trans inter_subset_left),
    hv _ g.isSignal g.nonneg hg (hs.trans inter_subset_right)⟩

end OAI.NumberTheory.Langlands.Profile
