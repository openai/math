module

public import OAI.NumberTheory.Langlands.Plaque.Geo.LastGeometry
import OAI.NumberTheory.Langlands.Plaque.Geo.GeoTransversal

/-!
# Completed measures: transversals and plaque area

Rerun the window cuts, starting with any partition into tubes from
`GeoTransversal` at the desired level, not having to change the level
even for the completed-measure cases.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace OAI.NumberTheory.Langlands.Plaque.Geo

lemma Completed.regular {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (l : Bool) {μ : Measure X} {s : Set X}
    (h : μ (frontier s) = 0) : RegularSet (mass l μ) s :=
  ⟨nullMeasurableSet_of_null_frontier h, h⟩

variable {J D H : Type} [MeasurableSpace J] [MeasurableSpace D] [MeasurableSpace H]
  [TopologicalSpace H] {G : Geo J D H}

/-- Lifting a plaque to the completion. -/
def Foot.completion (a : G.Foot) : G.completion.Foot :=
  ⟨a.base, ⟨a.mask.1,⟨a.mask.measurableSet.nullMeasurableSet, a.mask.isJordan.null⟩,
    a.mask.isJordan.compact⟩⟩

variable [Group J] [MulAction Jᵐᵒᵖ D] [Group H] [TopologicalSpace J] [TopologicalSpace D]

variable [IsTopologicalGroup J] [T2Space J] [LocallyCompactSpace J]
    [SecondCountableTopology J] [BorelSpace J]
    [T2Space D] [LocallyCompactSpace D] [SecondCountableTopology D] [BorelSpace D]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H]
    [SecondCountableTopology H] [BorelSpace H]
    (ok : G.OK)

variable {K : Subgroup J}

set_option linter.unusedSectionVars false

namespace OK

open Topology.Langlands

include ok

-- Tube volume by closing the mask; as a bonus, `Reads` is unchanged.
theorem completion_tube (co : IsCO K) (a : G.completion.Foot) :
    G.completion.Small (a.tube K) ∧
    G.completion.μ.real (a.tube K) ≤ a.area * G.vol.real K ∧
    (a.Reads K → G.completion.μ.real (a.tube K) = a.area * G.vol.real K) := by
  have := ok.countable
  have := ok.borel
  have := ok.compact
  let d : D := a.base
  let s : Set H := a.mask.1
  have hs : G.ν (frontier s) = 0 := a.mask.isJordan.null
  have hc : IsCompact (closure s) := a.mask.isJordan.compact
  let box (u : Set H) := u ×ˢ ((K : Set J) ×ˢ (univ : Set G.V))
  let tube (u : Set H) := G.view d '' box u
  have ic : IsCompact (tube (closure s)) :=
    (hc.prod (co.isCompact.prod isCompact_univ)).image (ok.continuous_view _)
  have cl : closure (tube s) = tube (closure s) := by
    apply Subset.antisymm
    · exact closure_minimal (image_mono (prod_mono subset_closure Subset.rfl)) ic.isClosed
    · refine (image_mono ?_).trans (image_closure_subset_closure_image (ok.continuous_view d))
      unfold box
      rw [closure_prod_eq]
      exact prod_mono Subset.rfl subset_closure
  have into : tube (interior s) ⊆ interior (tube s) :=
    interior_maximal (image_mono (prod_mono interior_subset Subset.rfl))
      (ok.openMap _ _ (isOpen_interior.prod (co.isOpen.prod isOpen_univ)))
  have sub : frontier (tube s) ⊆ tube (frontier s) := by
    rw [frontier,cl]
    rintro _ ⟨⟨f,⟨h,k⟩,rfl⟩,n⟩
    exact ⟨f,⟨⟨h,fun h' => n (into ⟨f,⟨h',k⟩,rfl⟩)⟩,k⟩,rfl⟩
  have null : G.μ (frontier (tube s)) = 0 := by
    have h : G.μ (tube (frontier s)) ≤ G.frameMass (box (frontier s)) :=
      (ok.law _).le (isClosed_frontier.measurableSet.prod
        (co.isOpen.measurableSet.prod MeasurableSet.univ))
    unfold box at h
    rw [ok.frame_box,hs,zero_mul] at h
    exact measure_mono_null sub (nonpos_iff_eq_zero.mp h)
  constructor
  · refine ⟨⟨Completed.regular true null,fun v => ?_, ?_⟩,
      show IsCompact (closure (tube s)) from cl.symm ▸ ic⟩
    · ext x
      simpa only [mem_preimage, ok.completion.as_blur] using ok.completion.tube_act a x K.one_mem v
    · filter_upwards [co.mem_nhds] with j hj using ok.completion.fixed_tube a K j hj
  · let b : G.Foot := ⟨d,⟨closure s, ⟨isClosed_closure.measurableSet,
      measure_mono_null frontier_closure_subset hs⟩, by simpa⟩⟩
    have cost : b.area = a.area := congrArg ENNReal.toReal (measure_closure_of_null_frontier hs)
    have mass : G.μ.real (b.tube K) = G.completion.μ.real (a.tube K) := by
      change G.μ.real (tube (closure s)) = _
      rw [← cl]
      exact congrArg ENNReal.toReal (measure_closure_of_null_frontier null)
    rw [← cost, ← mass]
    exact ⟨ok.tube_le co b, fun h => ok.tube_eq co
      (show InjOn _ (box (closure (closure s))) by rw [closure_closure]; exact h)⟩

private lemma completed_hit {s : Set (Completed true G.μ)}
    (hs : G.completion.Large s) (fix : Plaques.Fixed K s)
    (d h) {j} (hj : j ∈ K) (v) :
    G.completion.view d (h,j,v) ∈ s ↔ G.completion.shift d h ∈ s :=
  (hs.mem_blur ..).trans (Set.ext_iff.mp (fix j hj) _)

theorem completion_regular_hit (co : IsCO K)
    {s : Set (Completed true G.μ)}
    (hs : G.completion.Large s) (fix : Plaques.Fixed K s) (d) :
    RegularSet G.completion.ν (G.completion.shift d ⁻¹' s) := by
  let s₀ : Set D := s
  let t := G.shift d ⁻¹' s₀
  suffices G.ν (frontier t) = 0 from Completed.regular false this
  have := ok.countable
  have := ok.borel
  have sub : G.view d '' (frontier t ×ˢ ((K : Set J) ×ˢ univ)) ⊆ frontier s₀ := by
    rintro _ ⟨⟨h,j,v⟩,⟨hh,hj,-⟩,rfl⟩
    have c : Continuous fun h => G.view d (h,j,v) :=
      (ok.continuous_view d).comp (continuous_id.prodMk continuous_const)
    apply c.frontier_preimage_subset s₀
    rwa [show (fun h => G.view d (h,j,v)) ⁻¹' s₀ = t from
      Set.ext fun _ => ok.completed_hit hs fix d _ hj _]
  have h := (ok.law d).null (isClosed_frontier.measurableSet.prod
    (co.isOpen.measurableSet.prod MeasurableSet.univ))
    (measure_mono_null sub hs.null)
  rw [ok.frame_box,mul_eq_zero] at h
  exact h.resolve_right fun e => (ok.vol_pos co).ne' (by simp [Measure.real,e])

theorem completion_countable_tubes [Nonempty D] (co : IsCO K)
    {s : Set (Completed true G.μ)}
    (hs : G.completion.Large s) (fix : Plaques.Fixed K s)
    (U : Completed true G.μ → Set (Completed false G.ν)) (hU : ∀ d, U d ∈ 𝓝 1) :
    ∃ a : ℕ → G.completion.Foot,
      (∀ n, (a n).Reads K) ∧
      (∀ n, closure ((a n).mask : Set (Completed false G.ν)) ⊆ U (a n).base) ∧
      Pairwise (fun m n => Disjoint ((a m).tube K) ((a n).tube K)) ∧
      LocallyFinite (fun n => (a n).tube K) ∧
      ⋃ n, (a n).tube K = s := by
  obtain ⟨A,r,m,d,l,e⟩ := ok.countable_tubes co .univ (fun _ _ => rfl) U hU
  let B n := (A n).completion
  let a n : G.completion.Foot := ⟨(B n).base, ⟨_,
    (B n).mask.isJordan.inter_reg (ok.completion_regular_hit co hs fix (B n).base)⟩⟩
  have sub (n) : closure ((a n).mask : Set (Completed false G.ν)) ⊆
      closure ((B n).mask : Set (Completed false G.ν)) :=
    closure_mono (fun _ h => h.1)
  have eq n : (a n).tube K = (B n).tube K ∩ s := by
    ext x
    rw [Foot.mem_tube, mem_inter_iff, Foot.mem_tube]
    constructor
    · rintro ⟨h,⟨hh,hs₀⟩,j,hj,v,rfl⟩
      exact ⟨⟨h,hh,j,hj,v,rfl⟩,(ok.completed_hit hs fix _ _ hj _).mpr hs₀⟩
    · rintro ⟨⟨h,hh,j,hj,v,rfl⟩,hs₀⟩
      exact ⟨h,⟨hh,(ok.completed_hit hs fix _ _ hj _).mp hs₀⟩,j,hj,v,rfl⟩
  change Pairwise (fun i j => Disjoint ((B i).tube K) ((B j).tube K)) at d
  change LocallyFinite (fun n => (B n).tube K) at l
  change ⋃ n, (B n).tube K = univ at e
  have le n := (eq n).subset.trans inter_subset_left
  refine ⟨a, fun n => InjOn.mono (prod_mono (sub n) Subset.rfl) (r n),
    fun n => (sub n).trans (m n),
    fun _ _ ne => (d ne).mono (le _) (le _), l.subset le, ?_⟩
  simp_rw [eq]
  rw [← iUnion_inter,e,univ_inter]

variable [Nonempty D]

theorem completion_large :
    ∀ s ∈ G.plaques.large, s ∈ G.completion.plaques.large := by
  intro s hs
  obtain hs := (ok.matches.large _).mp hs
  exact (ok.completion.matches.large _).mpr
    ⟨Completed.regular true hs.null,hs.invariant,hs.smooth⟩

theorem completion_colorable {S : Set J} (h : G.plaques.Colorable K S) :
    G.completion.plaques.Colorable K S := by
  obtain ⟨n,f,h,d,e⟩ := h
  exact ⟨n, f, fun i => ⟨ok.completion_large _ (h i).1,(h i).2⟩, d, e⟩

end OK
end OAI.NumberTheory.Langlands.Plaque.Geo
