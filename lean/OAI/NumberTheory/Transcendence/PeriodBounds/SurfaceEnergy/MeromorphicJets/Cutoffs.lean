module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.FrameCalculus
public import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Smooth cutoffs and weights
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
open scoped ContDiff ComplexConjugate Manifold

variable [IsSurface S] {L M : Line S} {f g h s t e : S → ℂ} {x : S} {z : ℂ}

/-- Real smoothness. -/
abbrev Soft {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] (p : S → T) (x : S) :=
  ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ p x

lemma surface_real : IsManifold 𝓘(ℝ, ℂ) ∞ S := by
  apply isManifold_of_contDiffOn
  intro e d he hd
  have hc := HasGroupoid.compatible (G := contDiffGroupoid ∞ 𝓘(ℂ)) he hd
  exact ContDiffOn.restrict_scalars ℝ hc.1

omit [IsSurface S] in
lemma soft {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] {p : S → T} (h : HolAt p x) :
    Soft p x :=
  contMDiffAt_iff.mpr
    ⟨h.continuousAt, ((contMDiffAt_iff.mp h).2.of_le le_top).restrict_scalars ℝ⟩

omit [IsSurface S] in
lemma read_soft (c : Tile S) (hz : z ∈ c.source) :
    Soft f (c z) ↔ ContDiffAt ℝ ∞ (f ∘ c) z := by
  constructor
  · exact fun h => contMDiffAt_iff_contDiffAt.mp (h.comp z (soft (c.hol hz)))
  · intro h
    exact ((contMDiffAt_iff_contDiffAt.mpr h).comp_of_eq
      (soft (c.hol_symm (c.map_source hz))) (c.left_inv hz)).congr_of_eventuallyEq
        ((c.eventually_right_inverse (c.map_source hz)).mono fun _ hy => congrArg f hy.symm)

omit [IsSurface S] in
lemma soft_ofReal {r : S → ℝ} (hr : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ r x) :
    Soft (fun y => (r y : ℂ)) x :=
  (contMDiffAt_iff_contDiffAt.mpr Complex.ofRealCLM.contDiff.contDiffAt).comp x hr

/-- A smooth cutoff bounded by one, supported in u. -/
structure Cut (u : Set S) (f : S → ℂ) : Prop where
  soft (x : S) : Soft f x
  bound (x : S) : ‖f x‖ ≤ 1
  within : tsupport f ⊆ u

omit [IsSurface S] in
lemma Cut.off {u : Set S} (cf : Cut u f) (hx : x ∉ u) : f =ᶠ[𝓝 x] 0 :=
  notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (cf.within h))

omit [IsSurface S] in
lemma Cut.ofReal {u : Set S} (r : S → ℝ) (hr : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ r)
    (hb : ∀ x, r x ∈ Icc 0 1) (ho : ∀ x, x ∉ u → r =ᶠ[𝓝 x] 0) :
    Cut u (fun x => r x) := by
  refine ⟨fun x => soft_ofReal (hr x), fun x => ?_, fun x hx => ?_⟩
  · rw [Complex.norm_real, Real.norm_of_nonneg (hb x).1]
    exact (hb x).2
  · by_contra hn
    refine (notMem_tsupport_iff_eventuallyEq.mpr ?_) hx
    exact (ho x hn).mono fun _ h => by simp [h]

lemma cutoff [NormalSpace S] [SigmaCompactSpace S] {k u : Set S}
    (hk : IsClosed k) (hu : IsOpen u) (h : k ⊆ u) :
    ∃ f, Cut u f ∧ ∀ x ∈ k, f =ᶠ[𝓝 x] 1 := by
  have := surface_real (S := S)
  obtain ⟨r,hz,ho,hb⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed 𝓘(ℝ, ℂ)
    (n := ⊤) hu.isClosed_compl hk (disjoint_compl_left.mono_right h)
  exact ⟨_, Cut.ofReal _ r.contMDiff hb (fun _ hx => hz.filter_mono (nhds_le_nhdsSet hx)),
    fun _ hx => (ho.filter_mono (nhds_le_nhdsSet hx)).mono fun _ hy => by simp [hy]⟩

variable [CompactSpace S]

lemma cuts {ι : Type} {u : ι → Set S} (ho : ∀ i, IsOpen (u i)) (hc : ∀ x, ∃ i, x ∈ u i) :
    ∃ (a : Finset ι) (ρ : a → S → ℂ), (∀ i : a, Cut (u i) (ρ i)) ∧ ∑ i, ρ i = 1 := by
  have := surface_real (S := S)
  obtain ⟨a,ha⟩ := isCompact_univ.elim_finite_subcover u ho
    (fun x _ => mem_iUnion.mpr (hc x))
  obtain ⟨r,hr⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, ℂ)
    isClosed_univ (fun i : a => u i) (fun i => ho i) (fun x hx => by simpa using ha hx)
  refine ⟨a, fun i x => r i x, fun i => Cut.ofReal _ (r i).contMDiff
    (fun x => ⟨r.nonneg i x,r.le_one i x⟩)
    (fun x hx => notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hr i h))), ?_⟩
  ext x : 1
  rw [Finset.sum_apply, ← Complex.ofReal_sum, ← finsum_eq_sum_of_fintype,
    r.sum_eq_one (mem_univ x), Complex.ofReal_one, Pi.one_apply]

namespace Line

/-- Existence of continuous fiber norms. -/
lemma exists_weight (L : Line S) :
    ∃ w : S → ℝ, (∀ x, 0 < w x) ∧
      ∀ e x, L.Frame e x → ContinuousAt (fun y => ‖e y‖ * w y) x := by
  obtain ⟨a,ρ,hρ,sum⟩ := cuts L.isOpen (fun x => ⟨x,L.mem x⟩)
  refine ⟨fun x => ∑ i, ‖ρ i x‖ / ‖L.basis i x‖, fun x => ?_, fun e x he => ?_⟩
  · replace sum : ∑ i, ρ i x ≠ 0 := by
      rw [← Finset.sum_apply, sum]
      exact one_ne_zero
    obtain ⟨i,hi,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero sum
    refine Finset.sum_pos' (fun _ _ => by positivity) ⟨i,hi,
      div_pos (norm_pos_iff.mpr hn) (norm_pos_iff.mpr (L.ne _ _ ?_))⟩
    exact (hρ i).within (subset_closure hn)
  · simp_rw [Finset.mul_sum, ← mul_div_assoc, mul_div_right_comm, ← norm_div]
    apply tendsto_finsetSum
    intro i _
    by_cases hx : x ∈ L.domain i
    · exact (he.1.ratio (L.basis_frame hx)).continuousAt.norm.mul
        ((hρ i).soft x).continuousAt.norm
    · refine (continuousAt_const (y := (0:ℝ))).congr ?_
      exact ((hρ i).off hx).mono fun _ hy => by simp [hy]

end Line

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
