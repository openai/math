module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.IsProfile.Profile
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Far.Slice

/-! The exact far slice formula `fc:binary:far`. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Filter Topology _root_.MeasureTheory TimeGroup
open scoped ENNReal

variable {G : Ground} [G.Places] [G.Shrinking]

/-- At any Lie level the stabilizer at time zero is eventually
trivial after projection. -/
theorem eventually_trivial (q : LieQuotient G.K) :
    ∀ᶠ p in cofinite, ∀ χ, G.place χ = some p →
      ∀ d : G.Z, d • χ = χ → d.1.toAdd = 0 → TimeGroup.map q.proj d = 1 := by
  obtain ⟨u, hu, k⟩ := IsLie.nss_zpow q.G
  have nn : {d : G.Z | q.proj d.2 ∈ u} ∈ 𝓝 (1 : G.Z) :=
    ((map_continuous q.proj).comp continuous_snd).continuousAt
      (by simpa using hu)
  filter_upwards [Shrinking.tendsto nn] with p h χ hp d hd t
  have mem := MulAction.mem_stabilizer_iff.mpr hd
  have t' : d.1 = 1 := t
  exact Prod.ext t' (show q.proj d.2 = 1 from k _ (fun n => by
    rw [← map_zpow]
    have := h χ hp (d ^ n)
      (MulAction.mem_stabilizer_iff.mp (zpow_mem mem n)) (by simp [t'])
    simpa using this))

variable [G.LambdaRules] [G.OrbitRules] [G.Marginal]

theorem eventually_far_general {s : Set G.Z} (hs : IsCompact s)
    {b : Pattern G.Z} (q : LieQuotient G.K) (g : TimeGroup q.G → ℝ)
    (hg : b.height = g ∘ TimeGroup.map q.proj) :
    ∀ᶠ f in Far.escape G, ∀ a ∈ s,
      G.D b (a / f.jump) 1 f.pt = ENNReal.ofReal (f.duration a) * ENNReal.ofReal (b a) := by
  filter_upwards [Far.tendsto_prime.eventually (eventually_trivial q),
    Far.eventually_slice hs b.isCompact] with f k sl a ha
  have e :
      ∫⁻ d, ENNReal.ofReal (b (a / f.jump * d / 1)) ∂G.contact f.pt =
      ∫⁻ d, f.slice.indicator (fun _ => ENNReal.ofReal (b a)) d ∂G.contact f.pt := by
    apply lintegral_congr_ae
    filter_upwards [LambdaRules.fixes f.pt] with d hd
    rw [div_one]
    by_cases h : d ∈ f.slice
    · have hm := k _ f.label _ (f.fixes_rel hd) ((f.mem_slice_iff d).mp h)
      rw [Set.indicator_of_mem h, hg]
      simp only [Function.comp_apply]
      rw [div_eq_mul_inv, mul_assoc, map_mul, hm, mul_one]
    · have hm : a / f.jump * d ∉ b.carrier := fun m => h (sl a ha d hd m)
      simp [h, Pattern.of_notMem hm]
  rw [D, e, lintegral_indicator f.measurable_slice, setLIntegral_const, f.slice_mass,
    f.duration_eq, ENNReal.ofReal_mul (scale_pos _).le, mul_assoc]
  rw [mul_comm (ENNReal.ofReal (b a))]

theorem eventually_far_exact {s : Set G.Z} (hs : IsCompact s)
    {b : Pattern G.Z} (hb : b.IsProfile) :
    ∀ᶠ f in Far.escape G, ∀ a ∈ s,
      G.D b (a / f.jump) 1 f.pt = ENNReal.ofReal (f.duration a) * ENNReal.ofReal (b a) := by
  obtain ⟨q, g, -, hg⟩ := hb.smooth
  exact eventually_far_general hs q g hg

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
