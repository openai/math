module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.PrefixProjection
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionEnvelope
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.PrefixProjectionRotationAverage

/-!
# Passing from spins to all participants
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped unitInterval

namespace Sun

variable [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm} {ι : Type} [Finite ι]

open Rotor

variable [FoldFacts] [ActionFacts]

lemma fixedBody {r : Lights ι} (h : NaturalPrefixActions r) (n : ℕ) :
    StateHull (fixedSet (A := A) (t := t) r n) := by
  classical
  let := Fintype.ofFinite ι
  exact (disk_fixed h n).body ⟨_,(ray_projects h n (Classical.arbitrary _)).mem⟩

omit [ActionFacts] in

lemma antitone_fixed {r : Lights ι} (h : NaturalPrefixActions r) :
    Antitone (fixedSet (A := A) (t := t) r) := by
  classical
  let := Fintype.ofFinite ι
  exact fixed_anti h

omit [A.FlagInterpolation] [A.Fold] [FoldFacts] [ActionFacts] in
lemma ball (C : ℝ) : DiskClosed {x : StateSpace A t ι | dist x.val (AmbientSpace.step A t ι 0) ≤ C} :=
  (DiskClosed.closedBall _ _).preimage isometry_val wMap_val

variable [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
    [CoreFacts] [TensorFacts] [WarmFacts] [AmbientSpace.FoldBaseFacts]
    [Rotation]

lemma fixedAllBody {r : Lights ι} (h : NaturalPrefixActions r) :
    StateHull (⋂ n, fixedSet (A := A) (t := t) r n) := by
  classical
  let := Fintype.ofFinite ι
  apply (DiskClosed.iInter fun n => disk_fixed h n).body
  obtain ⟨_,C,g⟩ := envelope ι t.width
  -- Warm a step to witness bounded orbit
  let v := ((Region.dark 0).all ι).step A t 0
  let w := warm t v
  let p := AmbientSpace.step A t ι 0
  let R := dist (AmbientSpace.embed t v) p + C
  have k (n) : dist (project (fixedSet r n) w).val p ≤ R :=
    ray_transfer h (ball R).closed (ball R).geoconvex fun _ hg =>
      (g le_rfl h (heats_step 0) n _ hg).dist_le
  refine ⟨_, (Reynolds.project_decreasing (fixed_anti h)
    (fun n => (disk_fixed h n).closed.isComplete)
    (fun n => ray_projects h n w) ⟨(dist w.val p + R) ^ 2, ?_⟩).1.mem⟩
  rintro _ ⟨n,rfl⟩
  beta_reduce
  rw [← dist_val]
  exact pow_le_pow_left₀ dist_nonneg
    ((dist_triangle_right _ _ p).trans (by gcongr; exact k n)) _

lemma converge_prefixProject {r : Lights ι} (h : NaturalPrefixActions r) {R : ℕ} (v : A (innerLabels ι R)) :
    Tendsto (fun n => project (fixedSet r n) (warm t v)) atTop (𝓝 (bulb t r v)) := by
  exact Reynolds.tendsto_project_iInter (antitone_fixed h)
    (fun n => (fixedBody h n).closed.isComplete) (fun n => (fixedBody h n).geoconvex)
    (fixedAllBody h).nonempty _

lemma carries {r : Lights ι} (h : NaturalPrefixActions r)
    {R : ℕ} {v : A (innerLabels ι R)} {s : Set (StateSpace A t ι)} (hc : IsClosed s) (hg : Geoconvex s)
    (hs : ∀ n, ∀ g ∈ r n, spin 0 n g (warm t v) ∈ s) :
    participants t r v ⊆ s := by
  classical
  let := Fintype.ofFinite ι
  have k (n) := ray_transfer h hc hg (hs n)
  rintro x (rfl | rfl | ⟨n,_,hn,rfl⟩ | ⟨n,rfl⟩)
  · exact hc.mem_of_tendsto (converge_prefixProject h v) (.of_forall k)
  · simpa only [spin_one] using hs 0 _ (ray_one h 0)
  · exact hs n _ hn
  · exact k n

lemma prefixProject_bounds (w : ℝ) :
    ∃ (a : Bond) (C : ℝ), ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm},
      t.width ≤ w → ∀ {r : Lights ι}, NaturalPrefixActions r →
        ∀ {R : ℕ} {v : A (innerLabels ι R)}, Heats t v →
          ∀ x ∈ participants t r v, MaxwellEstimates a C v x := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨a,C,k⟩ := envelope ι w
  refine ⟨a,C,?_⟩
  intro A _ _ t hw r h R v hv x hx
  have s := k hw h hv
  exact
    ⟨carries h (isClosed_close ..) (geoconvex_close ..)
      (fun n _ g => (s n _ g).close) hx,
     carries h (isClosed_tails ..) (geoconvex_tails ..)
      (fun n _ g => (s n _ g).low) hx,
     carries h (isClosed_tails ..) (geoconvex_tails ..)
      (fun n _ g => (s n _ g).high) hx,
     carries h (ball _).closed (ball _).geoconvex
      (fun n _ g => (s n _ g).dist_le) hx⟩

lemma participants_length {r : Lights ι} (h : NaturalPrefixActions r)
      {R : ℕ} {v : A (innerLabels ι R)} (hv : Heats t v)
      {x : StateSpace A t ι} (hx : x ∈ participants t r v) :
    x.length = (warm t v).length := by
  classical
  let := Fintype.ofFinite ι
  obtain ⟨a,C,k⟩ := envelope ι t.width
  let s := {y : StateSpace A t ι | y.Close a (R+1)} ∩ length ⁻¹' {(warm t v).length}
  suffices x ∈ s from this.2
  refine carries h ?_ ?_ ?_ hx
  · exact (continuousOn_length _ _).preimage_isClosed_of_isClosed (isClosed_close ..)
      isClosed_singleton
  · rintro y ⟨cy,ey⟩ z ⟨cz,ez⟩ p
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff] at cy ey cz ez
    refine ⟨geoconvex_close _ _ cy cz p, ?_⟩
    rw [Set.mem_preimage, Set.mem_singleton_iff,
        length_chord cy.localized cz.localized, ey, ez]
    ring
  · exact fun n _ g => ⟨(k le_rfl h hv n _ g).close, ray_length _ h g (localized_warm hv)⟩

end Sun

theorem PrefixProjectionLaw.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
    [CoreFacts] [TensorFacts] [WarmFacts] [ActionFacts] [AmbientSpace.FoldBaseFacts]
    [FoldFacts] [Rotation] : PrefixProjectionLaw where
  fixedBody := Sun.fixedBody
  fixedAllBody := Sun.fixedAllBody
  antitone_fixed := Sun.antitone_fixed
  spread_warm := Sun.spread_warm
  participants_length := Sun.participants_length
  converge_prefixProject := Sun.converge_prefixProject

theorem PrefixBoundLaw.of_prerequisites [Arena.Facts] [Arena.ReynoldsFact] [AmbientSpace.AmbientFacts]
    [CoreFacts] [TensorFacts] [WarmFacts] [ActionFacts] [AmbientSpace.FoldBaseFacts]
    [FoldFacts] [Rotation] : PrefixBoundLaw where
  prefixProject_bounds := Sun.prefixProject_bounds

end OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace
