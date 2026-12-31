module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.Joint

/-!
# Orbit witness

The geometric construction in `fc:topos:descent`, of a graph pattern
avoiding the identity whose diagonal intersection prescribes a
constant order on exactly one orbit. For uniformity (including at
infinity) we use a positive time slab meeting the stabilizer, and
only need that the slab mass there is strictly positive, not the
marginal formula.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open Langlands

open _root_.MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

variable {G : Ground} [G.Places] [G.OrbitRules]

theorem exists_fix_pos (χ : G.Pt) : ∃ z : G.Z, z • χ = χ ∧ 0 < z.1.toAdd := by
  cases h : G.place χ with
  | none =>
    obtain ⟨z, hz, t⟩ := OrbitRules.time_infinite χ h 1
    exact ⟨z, hz, by rw [t]; exact zero_lt_one⟩
  | some p =>
    obtain ⟨z, hz, t⟩ := (OrbitRules.time_finite χ p h (Real.log p.val)).mpr ⟨1, by simp⟩
    exact ⟨z, hz, by rw [t]; exact log_prime_pos p⟩

variable [G.LambdaRules]

private theorem contact_slab {I : Set ℝ} (hI : IsCompact I)
    {χ ψ : G.Pt} (h : G.place χ = G.place ψ) :
    G.contact χ {z : G.Z | z.1.toAdd ∈ I} = G.contact ψ {z : G.Z | z.1.toAdd ∈ I} := by
  obtain ⟨d, rfl⟩ := (OrbitRules.place_eq χ ψ).mp h
  rw [← LambdaRules.conj χ d, Measure.map_apply (by fun_prop) (compact_time hI).measurableSet]
  congr 1
  ext z
  simp

variable [G.Separated]

private theorem exists_slab (χ : G.Pt) :
    ∃ s : Set G.Z, IsCompact s ∧ 1 ∉ s ∧ G.contact χ s ≠ 0 ∧
      G.incidence 1 1 s = G.place ⁻¹' {G.place χ} ∧
      ∀ ψ, G.place ψ = G.place χ → G.contact ψ s = G.contact χ s := by
  obtain ⟨d, hd, t⟩ := exists_fix_pos χ
  obtain ⟨I, hI, nh, pos⟩ := exists_compact_subset isOpen_Ioi (mem_Ioi.mpr t)
  let u := {z : G.Z | z.1.toAdd ∈ I}
  have nz : G.contact χ u ≠ 0 :=
    LambdaRules.positive hd
      (by rintro rfl; simp at t) (continuous_fst.toAdd.continuousAt
        (mem_interior_iff_mem_nhds.mp nh))
  let s := Prod.fst '' joint u (G.place ⁻¹' {G.place χ})
  have cs : IsCompact s :=
    (compact_joint (compact_time hI) (OrbitRules.compact _)).image continuous_fst
  have su : s ⊆ u := by rintro _ ⟨x, h, rfl⟩; exact h.1.1
  have ps {z} (hz : z ∈ s) : 0 < z.1.toAdd := pos (su hz)
  have eq (ψ) (h : G.place ψ = G.place χ) : G.contact ψ s = G.contact χ u := by
    apply Eq.trans _ (contact_slab hI h)
    apply measure_congr
    filter_upwards [LambdaRules.fixes ψ] with z hz
    exact propext ⟨fun k => su k, fun k => ⟨(z, ψ), ⟨⟨k, h⟩, hz⟩, rfl⟩⟩
  refine ⟨s, cs, fun h => ?_, (eq χ rfl).symm ▸ nz, ?_,
    fun _ h => (eq _ h).trans (eq χ rfl).symm⟩
  · have := ps h
    simp at this
  ext ψ
  rw [mem_incidence_one]
  constructor
  · rintro ⟨z, hz, fix⟩
    have pz := ps hz
    obtain ⟨⟨_, θ⟩, ⟨⟨_, k⟩, fix'⟩, rfl⟩ := hz
    exact (Separated.eq pz fix fix').trans k
  · intro h
    by_contra! hn
    apply nz
    rw [← eq ψ h]
    have : ∀ᵐ z ∂G.contact ψ, z ∉ s := by
      filter_upwards [LambdaRules.fixes ψ] with z hz using fun k => hn _ k hz
    simpa [ae_iff] using this

theorem orbit_witness (G : Ground) [G.Places] [G.OrbitRules] [G.LambdaRules] [G.Separated]
    (v) (r : ℝ) (_hr : 0 ≤ r) :
    ∃ b : Pattern G.Z, 1 ∉ b.carrier ∧
      G.incidence 1 1 b.carrier = G.place ⁻¹' {v} ∧
      ∀ χ, G.place χ = v → G.D b 1 1 χ = ENNReal.ofReal r := by
  obtain ⟨χ, rfl⟩ := OrbitRules.surjective (G := G) v
  obtain ⟨s, hs, out, nz, e, k⟩ := exists_slab χ
  let t := ENNReal.ofReal r / G.contact χ s
  have ht : t ≠ ∞ := ENNReal.div_ne_top ENNReal.ofReal_ne_top nz
  refine ⟨Pattern.const s hs t.toNNReal, out, e, fun ψ h => ?_⟩
  have eq (x : G.Z) :
      ENNReal.ofReal (Pattern.const s hs t.toNNReal x) = s.indicator (fun _ => t) x := by
    by_cases hx : x ∈ s <;> simp [Pattern.const_apply, hx, ht]
  rw [D_one, duration]
  simp only [eq, lintegral_indicator hs.measurableSet, setLIntegral_const, k ψ h]
  exact ENNReal.div_mul_cancel nz (LambdaRules.finite χ hs out)

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
