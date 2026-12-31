module

public import OAI.NumberTheory.Langlands.RS.IntegralFE
public import OAI.Analysis.Langlands.MellinIntegral

/-!
# Mellin analyticity for balanced integrals
-/

public section

namespace OAI.NumberTheory.Langlands

open MeasureTheory Filter
open scoped Topology
set_option autoImplicit false

section
variable {I : Mer} {f : ℂ → ℂ} {r : ℝ}

lemma Mer.agrees_of_eq_right (hf : AnalyticOnNhd ℂ f {s | r < s.re})
    (h : I =ᶠ[comap Complex.re atTop] f) {s : ℂ} (hs : r < s.re) :
    I ∈ Mer.Reg s ∧ I s = f s := by
  obtain ⟨b,hb⟩ := eventually_atTop.mp (eventually_comap.mp h)
  obtain ⟨c,hc⟩ := exists_gt (max r b)
  obtain ⟨hr,hc⟩ := max_lt_iff.mp hc
  let z : ℂ := c
  have top : meromorphicOrderAt (fun s => I s - f s) z = ⊤ := by
    rw [meromorphicOrderAt_eq_top_iff]
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have : b < z.re := by simpa [z] using hc
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds this)] with s hs
    exact sub_eq_zero.mpr (hb _ hs.le _ rfl)
  have hm : MeromorphicOn (fun s => I s - f s) {s | r < s.re} :=
    fun s hs => (I.meromorphic s).sub (hf s hs).meromorphicAt
  have o : meromorphicOrderAt (fun s => I s - f s) s = ⊤ := by
    by_contra h
    exact hm.meromorphicOrderAt_ne_top_of_isPreconnected
      (convex_halfSpace_gt Complex.reLm.isLinear r).isPreconnected
      hs (show r < z.re by simpa [z] using hr) h top
  have e : I =ᶠ[𝓝[≠] s] f :=
    (meromorphicOrderAt_eq_top_iff.mp o).mono fun _ => sub_eq_zero.mp
  exact ⟨Mer.analyticAt_congr_of_eq e (hf s hs), Mer.apply_eq e (hf s hs).meromorphicNFAt⟩
end

namespace RS

open Analysis.Langlands

variable {K : Type} [CommRing K] [TopologicalSpace K] [UnitVol K]
  {m : ℕ} [MeasurableSpace (MGL m K)]
  {b : Balanced} {μ : Measure (MGL m K)}
  {W : MGL (b.rank m) K → ℂ} {W' : MGL m K → ℂ}
  {Φ : (Fin m → K) → ℂ}

lemma analyticAt_bIntegral {s : ℂ}
    (hi : ∀ᶠ t in 𝓝 s, Integrable (bFn b W W' Φ t) μ) :
    AnalyticAt ℂ (bIntegral b μ W W' Φ) s := by
  refine analyticAt_mellinIntegral MGL.detNorm MGL.detNorm_pos ?_ hi
  intro t g
  rw [smul_eq_mul, ← MGL.nu_apply, mul_comm]
  cases b with
  | equal => simp [bFn, ieqFn]
  | adj =>
    unfold bFn
    simp only [iadjFn, mul_assoc, ← MGL.nu_add, show 0 - (1:ℂ)/2 + t = t - 1/2 by ring]

lemma analyticOnNhd_bIntegral {r : ℝ}
    (hi : ∀ s : ℂ, r < s.re → Integrable (bFn b W W' Φ s) μ) :
    AnalyticOnNhd ℂ (bIntegral b μ W W' Φ) {s | r < s.re} :=
  fun _ hs => analyticAt_bIntegral <|
    (Complex.continuous_re.continuousAt.eventually (lt_mem_nhds hs)).mono hi

lemma IsIntegral.agrees {I} (h : IsIntegral b μ W W' Φ I) {r : ℝ}
    (hi : ∀ s : ℂ, r < s.re → Integrable (bFn b W W' Φ s) μ)
    {s : ℂ} (hs : r < s.re) :
    I ∈ Mer.Reg s ∧ I s = bIntegral b μ W W' Φ s :=
  Mer.agrees_of_eq_right (analyticOnNhd_bIntegral hi) (h.mono fun _ => And.right ∘ And.right) hs

end RS
end OAI.NumberTheory.Langlands
