module

public import OAI.NumberTheory.Langlands.Profile.Pull
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.Profile.ConvDense
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.Cyl

/-!
# Approximation by cylindrical profiles

Each profile on a second countable compact group can be approximated by
continuous profiles pulled from Lie quotients with unchanged mass and moment.
Use convolution with a cylindrical approximate identity of mass and moment one.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Profile

open Function Topology Filter _root_.MeasureTheory Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

theorem pull_projOfLE_proj {q r : LieQuotient G} (h : q ≤ r)
    (f : Profile q.G) :
    (f.pull (LieQuotient.projOfLE h)).pull r.proj = f.pull q.proj := by
  ext z
  simp [TimeGroup.map]

variable [SecondCountableTopology G] [T2Space G]

theorem exists_pull_approx (f : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∃ (q : LieQuotient G) (g : Profile q.G), Continuous g.toFun ∧
      g.mass = f.mass ∧ g.moment = f.moment ∧ dist f (g.pull q.proj) < ε := by
  obtain ⟨U, hU, conv⟩ := f.exists_nhds_convolve_dist_le (half_pos hε)
  rw [show (1 : TimeGroup G) = (1, 1) from rfl, nhds_prod_eq] at hU
  obtain ⟨I, hI, V, hV, hs⟩ := mem_prod_iff.mp hU
  obtain ⟨q, W, hW, h1, hWV⟩ := LieQuotient.basis hV
  have hw : I ×ˢ W ∈ 𝓝 (1 : TimeGroup q.G) :=
    prod_mem_nhds hI (hW.mem_nhds (by simpa using h1))
  obtain ⟨k, hk, hd, hks⟩ := exists_dual_mass_one hw
  have hk' : (k.pull q.proj).mass = 1 := by
    rw [mass_pull k _ q.proj_surjective, hk]
  have hk'' : (k.pull q.proj).moment = 1 := by
    rw [moment_pull k _ q.proj_surjective, ← mass_dual, hd, hk]
  have sub : support (k.pull q.proj) ⊆ U := fun z hz =>
    let h := hks (show TimeGroup.map q.proj z ∈ support k from hz)
    hs ⟨h.1, hWV h.2⟩
  let p := f.convolve (k.pull q.proj)
  let π := TimeGroup.map q.proj
  let g (z : TimeGroup q.G) := ∫ y, f y * k ((π y)⁻¹ * z) ∂TimeGroup.kappa G
  have e : g ∘ π = p.toFun := by
    funext z
    simp [g, p, π, convolve_apply]
  have quo : IsQuotientMap π := TimeGroup.isQuotientMap_map _ q.proj_surjective
  have hc : Continuous g := by
    rw [quo.continuous_iff, e]
    exact continuous_convolve ..
  have hcpt : HasCompactSupport g := by
    rw [← TimeGroup.hasCompactSupport_map_iff _ q.proj_surjective, e]
    exact p.hasCompactSupport
  have hg : 0 ≤ g := by
    intro z
    obtain ⟨z, rfl⟩ := quo.surjective z
    exact (congrFun e z).ge.trans' (p.nonneg z)
  let g' : Profile q.G := ⟨g, .of_continuous hc hcpt, hg⟩
  have he : g'.pull q.proj = p := coe_injective e
  refine ⟨q, g', hc, ?_, ?_, ?_⟩
  · rw [← mass_pull _ _ q.proj_surjective, he]
    simp [p, hk']
  · rw [← moment_pull _ _ q.proj_surjective, he]
    simp [p, hk'']
  · rw [he, dist_comm]
    exact (conv _ hk' sub).2.trans_lt (half_lt_self hε)

theorem eventually_approx (f : Profile G) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q : LieQuotient G in atTop, ∃ g : Profile q.G, Continuous g.toFun ∧
      g.mass = f.mass ∧ g.moment = f.moment ∧ dist f (g.pull q.proj) < ε := by
  obtain ⟨q, g, hc, h, h', hd⟩ := f.exists_pull_approx hε
  filter_upwards [eventually_ge_atTop q] with r hr
  have surj := LieQuotient.projOfLE_surjective hr
  exact ⟨g.pull _, hc.comp (TimeGroup.map _).continuous,
    (mass_pull _ _ surj).trans h, (moment_pull _ _ surj).trans h',
    by rwa [pull_projOfLE_proj]⟩

theorem dense_cyl :
    Dense {f : Profile G | ∃ (q : LieQuotient G) (g : Profile q.G), g.pull q.proj = f} := by
  intro f
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨q, g, -, -, -, h⟩ := f.exists_pull_approx hε
  exact ⟨_, ⟨q, g, rfl⟩, h⟩

end OAI.NumberTheory.Langlands.Profile
