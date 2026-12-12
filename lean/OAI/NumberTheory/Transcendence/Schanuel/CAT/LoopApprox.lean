module
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Uniform approximation by chord patching
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.CAT

open Filter
open scoped unitInterval Topology NNReal

variable {X : Type*} [MetricSpace X] [Space X]
variable {K : Type*} [TopologicalSpace K]

/-- Blend two maps continuously, with variable parameter. -/
def patch (a b : C(K, X)) (t : C(K, I)) : C(K, X) :=
  ⟨fun z => chord (a z) (b z) (t z), by fun_prop⟩

@[simp] theorem patch_apply (a b : C(K, X)) (t : C(K, I)) (z : K) :
    patch a b t z = chord (a z) (b z) (t z) := rfl

variable [CompactSpace K] {S : Set C(K, X)}

/-- Pointwise approximation plus closure under continuous patching
gives uniform approximation. -/
theorem patch_pointwise (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ t, patch a b t ∈ S)
    (hn : S.Nonempty) (f : C(K, X))
    (hf : ∀ z : K, ∀ ε > 0, ∃ g ∈ S, dist (f z) (g z) < ε) :
    f ∈ closure S := by
  classical
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  let U (g : S) := {z : K | dist (f z) (g.1 z) < ε/4}
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover U
    (fun g => isOpen_lt (f.continuous.dist g.1.continuous) continuous_const)
    (fun z _ => by
      obtain ⟨g, hg, h⟩ := hf z (ε/4) (by positivity)
      exact Set.mem_iUnion.mpr ⟨⟨g, hg⟩, h⟩)
  have claim (T : Finset S) : ∃ g ∈ S, ∀ h ∈ T, ∀ z ∈ U h, dist (f z) (g z) ≤ ε/2 := by
    induction T using Finset.induction_on with
    | empty =>
      obtain ⟨g, hg⟩ := hn
      exact ⟨g, hg, by simp⟩
    | @insert a T _ ih =>
      obtain ⟨g, hg, hi⟩ := ih
      let t : C(K, I) := ⟨fun z => Set.projIcc 0 1 zero_le_one
        ((ε/2 - dist (f z) (a.1 z))/(ε/4)), by fun_prop⟩
      refine ⟨patch g a.1 t, hp g hg _ a.2 t, ?_⟩
      intro h hh z hz
      rw [patch_apply]
      rcases Finset.mem_insert.mp hh with rfl|hh
      · change dist (f z) _ < ε/4 at hz
        have ht : t z = 1 := Set.projIcc_of_right_le zero_le_one
          ((le_div_iff₀ (by positivity)).mpr (by linarith))
        rw [ht, chord_one]
        linarith
      specialize hi h hh z hz
      by_cases hnear : dist (f z) (a.1 z) ≤ ε/2
      · have hg' : g z ∈ Metric.closedBall (f z) (ε/2) := by simpa [dist_comm] using hi
        have ha' : a.1 z ∈ Metric.closedBall (f z) (ε/2) := by simpa [dist_comm] using hnear
        rw [dist_comm]
        exact Geoconvex.closedBall _ _ hg' ha' _
      · have ht : t z = 0 := Set.projIcc_of_le_left zero_le_one
          ((div_le_iff₀ (by positivity)).mpr (by linarith))
        rwa [ht, chord_zero]
  obtain ⟨g, hg, h⟩ := claim T
  refine ⟨g, hg, lt_of_le_of_lt ?_ (half_lt_self he)⟩
  refine (ContinuousMap.dist_le (by positivity)).mpr fun z => ?_
  obtain ⟨a, ha, hz⟩ := Set.mem_iUnion₂.mp (hT (Set.mem_univ z))
  exact h a ha z hz

theorem patch_dense [Nonempty K] (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ t, patch a b t ∈ S)
    (f : C(K, X)) (hf : ∀ z, ContinuousMap.const K (f z) ∈ closure S) :
    f ∈ closure S := by
  have h (z) (ε) (he : 0 < ε) : ∃ g ∈ S, dist (f z) (g z) < ε := by
    obtain ⟨g, hg, h⟩ := Metric.mem_closure_iff.mp (hf z) ε he
    exact ⟨g, hg, (ContinuousMap.dist_apply_le_dist (f := ContinuousMap.const K (f z)) z).trans_lt h⟩
  obtain ⟨g, hg, _⟩ := h (Classical.arbitrary K) 1 one_pos
  exact patch_pointwise hp ⟨g, hg⟩ f h

theorem patch_closed [Nonempty K] (hp : ∀ a ∈ S, ∀ b ∈ S, ∀ t, patch a b t ∈ S)
    (hS : IsClosed S)
    (f : C(K, X)) (hf : ∀ z, ContinuousMap.const K (f z) ∈ S) :
    f ∈ S :=
  hS.closure_subset (patch_dense hp f (fun z => subset_closure (hf z)))
