module

public import OAI.NumberTheory.Transcendence.Geo.Proj.AmpleRel

/-!
# Ampleness on clopen covers
-/

public section
noncomputable section

open AlgebraicGeometry CategoryTheory Filter

namespace OAI.NumberTheory.Transcendence.LineBundle

variable {X : Scheme.{0}} {L : X.Line}

/-- Extend a line bundle section from a clopen set by zero. -/
theorem RegOn.extend_clopen {U : X.Opens} {s : X.Raw} (hs : L.RegOn U s)
    (hc : IsClosed (U : Set X)) :
    ∃ t : X.Raw, L.Reg t ∧ (∀ x ∈ U, t x = s x) ∧ X.unitOpen t = U ⊓ X.unitOpen s := by
  classical
  let t : X.Raw := fun x => if x ∈ U then s x else 0
  have ht : L.Reg t := by
    intro x
    by_cases hx : x ∈ U
    · exact (hs hx).congr (mem_of_superset (U.isOpen.mem_nhds hx)
        (fun _ hy => (ite_eq_left hy).symm))
    · exact (L.regAt_zero x).congr (mem_of_superset (hc.isOpen_compl.mem_nhds hx)
        (fun _ hy => (ite_eq_right hy).symm))
  refine ⟨t, ht, fun _ hx => ite_eq_left hx, ?_⟩
  ext x
  change x ∈ X.unitOpen t ↔ x ∈ U ∧ x ∈ X.unitOpen s
  by_cases hx : x ∈ U
  · rw [and_iff_right hx, ht.mem_unitOpen, (hs hx).mem_unitOpen]
    simp [t,hx]
  · simp [hx, ht.mem_unitOpen, t]

theorem isAmple_of_clopen [CompactSpace X]
    (h : ∀ x : X, ∃ U : X.Opens, x ∈ U ∧ IsClosed (U : Set X) ∧ L.IsAmpleOn U) :
    L.IsAmple := by
  refine ⟨inferInstance, fun x => ?_⟩
  obtain ⟨U, hx, hc, ha⟩ := h x
  obtain ⟨n, hn, s, hs, hu, ha⟩ := (isAmpleOn_iff.mp ha).2 x hx
  obtain ⟨t, ht, e, ew⟩ := hs.extend_clopen hc
  exact ⟨n, hn, t, ht, by rwa [e x hx], by rwa [ew]⟩

theorem isAmple_iff_clopen {ι : Type*} [Finite ι] (U : ι → X.Opens)
    (hc : ∀ i, IsClosed (U i : Set X)) (cov : ∀ x : X, ∃ i, x ∈ U i) :
    L.IsAmple ↔ ∀ i, L.IsAmpleOn (U i) := by
  constructor
  · intro h i
    have := h.compactSpace
    exact h.on (hc i).isCompact
  · intro h
    have : CompactSpace X := by
      constructor
      rw [← Set.iUnion_eq_univ_iff.mpr (show ∀ x, ∃ i, x ∈ (U i : Set X) from cov)]
      exact isCompact_iUnion fun i => (isAmpleOn_iff.mp (h i)).1
    exact isAmple_of_clopen fun x => let ⟨i,hx⟩ := cov x; ⟨_, hx, hc i, h i⟩

theorem IsAmple.opensRange {Y : Scheme.{0}} (p : Y ⟶ X) [IsOpenImmersion p]
    (h : (p.lineMap L).IsAmple) : L.IsAmpleOn p.opensRange := by
  unfold IsAmpleOn
  rw [← Scheme.Hom.isoOpensRange_inv_comp, Scheme.Hom.comp_lineMap]
  exact h.pull_affine _

theorem isAmple_iff_clopen_cover {ι : Type*} [Finite ι] {Y : ι → Scheme.{0}}
    (p : ∀ i, Y i ⟶ X) [∀ i, IsOpenImmersion (p i)] [∀ i, IsClosedImmersion (p i)]
    (cov : ∀ x : X, ∃ i, x ∈ Set.range (p i)) :
    L.IsAmple ↔ ∀ i, ((p i).lineMap L).IsAmple :=
  ⟨fun h _ => h.pull_affine _, fun h =>
    (isAmple_iff_clopen (fun i => (p i).opensRange)
      (fun i => (p i).isClosedMap.isClosed_range) cov).mpr fun i => (h i).opensRange _⟩

end OAI.NumberTheory.Transcendence.LineBundle
