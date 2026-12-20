module

public import OAI.NumberTheory.RankCircuits.LT.Amp.Haar

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.Amp

open Filter Topology

open MeasureTheory

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
  [MeasurableSpace G] [BorelSpace G]

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H]

set_option linter.unusedSectionVars false

variable {A : Amp G}

lemma Density.push_open {p : G → H} (hp : IsOpenEmbedding p)
    {μ : Measure H} {φ : G → ℂ} (d : A.Density (μ.comap p) φ) :
    (A.push p).Density μ (Function.extend p φ 0) := by
  let ψ := Function.extend p φ 0
  have e (x) : ψ (p x) = φ x := hp.injective.extend_apply _ _ _
  have z (y) (h : y ∉ Set.range p) : ψ y = 0 := Function.extend_apply' _ _ _ h
  have k := d.compact.image hp.continuous
  have s : Function.support ψ ⊆ p '' tsupport φ := by
    intro y hy
    by_cases h : y ∈ Set.range p
    · obtain ⟨x,rfl⟩ := h
      exact ⟨x,subset_tsupport _ (by simpa [Function.mem_support,e] using hy),rfl⟩
    exact (hy (z y h)).elim
  have c : Continuous ψ := by
    rw [continuous_iff_continuousAt]
    intro y
    by_cases h : y ∈ p '' tsupport φ
    · obtain ⟨x,_,rfl⟩ := h
      rw [← hp.continuousAt_iff, show ψ ∘ p = φ from funext e]
      exact d.cont.continuousAt
    exact continuousAt_const.congr (Filter.eventually_of_mem
      (k.isClosed.isOpen_compl.mem_nhds h) fun x hx =>
      (not_not.mp (show ¬ ψ x ≠ 0 from fun hn => hx (s hn))).symm)
  have t := d.push_map hp.continuous c (.of_support_subset_isCompact k s) e
  rw [hp.measurableEmbedding.map_comap] at t
  exact t.unrestrict z

lemma Smooth.push_open (a : A.Smooth) {p : G →* H} (hp : IsOpenEmbedding p) :
    (A.push p).Smooth := by
  have := Measure.IsHaarMeasure.comap (mH := inferInstance) Measure.haar hp
  obtain ⟨_,d⟩ := a.exists_density (Measure.haar.comap p)
  exact ⟨_, d.push_open hp⟩

variable {K : Subgroup G}

lemma density_sub (k : IsCompact (K : Set G)) (o : IsOpen (K : Set G))
    (μ : Measure G) [μ.IsHaarMeasure] :
    (sub K).Density μ ((K : Set G).indicator (fun _ => (μ.real K : ℂ)⁻¹)) := by
  let c : ℂ := (μ.real K : ℂ)⁻¹
  let φ := (K : Set G).indicator (fun _ => c)
  have s : Function.support φ ⊆ K := Set.support_indicator_subset ..
  have cnt : Continuous φ := continuous_const.indicator (by
    rw [(isClopen_iff_frontier_eq_empty.mp ⟨k.isClosed,o⟩)]
    simp)
  have d := density_ofDensity μ cnt (.of_support_subset_isCompact k s)
  have a : (ofDensity μ φ).Avg K := by
    refine ⟨d.within.mono s, ?_, ?_⟩
    · have r : 0 < μ.real K := ENNReal.toReal_pos
        (μ.measure_pos_of_mem_nhds (o.mem_nhds K.one_mem)).ne' k.measure_lt_top.ne
      rw [d.mass]
      unfold φ
      rw [integral_indicator o.measurableSet, setIntegral_const,Complex.real_smul]
      exact mul_inv_cancel₀ (by exact_mod_cast r.ne')
    · intro x hx
      have e : (fun y => φ (x⁻¹*y)) = φ := by
        classical
        funext y
        simp [φ, Set.indicator, K.mul_mem_cancel_left (K.inv_mem hx)]
      have d' := d.point_mul x
      rw [e] at d'
      exact d'.eq d
  rw [(avg_sub k).unique a]
  exact d

lemma has_sub (k : IsCompact (K : Set G)) (o : IsOpen (K : Set G)) :
    (sub K).Has ((K : Set G).indicator (fun _ => (Measure.haar.real (K : Set G) : ℂ)⁻¹)) :=
  density_sub k o _

lemma smooth_subgroup (o : IsOpen (K : Set G)) : (sub K).Smooth := by
  by_cases k : IsCompact (K : Set G)
  · exact (has_sub k o).smooth
  rw [sub_of_not_compact k]; exact smooth_zero

end OAI.NumberTheory.RankCircuits.LT.Amp
