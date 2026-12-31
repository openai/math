module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build.Canon
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.SameCalls

/-!
# Uniqueness of the canonical law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build

open MeasureTheory Filter Set Topology

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
  {I : Type} [Fintype I]

omit [Fintype I] in
theorem probe_score (z : Vec I) (E : Edges D I) (p : Label D I)
    (h : Fits z p) (d : p.i ≠ p.j) :
    ∃ q : Probe D z, q.i = p.i ∧ q.j = p.j ∧ q.f = p.f ∧ E.read q = value z E p := by
  refine ⟨⟨p.i,p.j,p.f,d, ?_⟩, rfl, rfl, rfl, ?_⟩
  · exact { p.test with support := by simpa [Fits,zone,d] using h }
  · ext
    simp [value,spectra,d,Edges.read,Edges.score]

variable {F : Family D} {z : Vec I} {E G : Edges D I}

theorem Canonical.same (h : Canonical F z E) (k : Canonical F z G) :
    SameCalls E.mean G.mean
      (fun p : {p : Label D I // Fits z p} => value z E p)
      (fun p => value z G p) := by
  intro J _ p c
  let l := Finset.univ.toList.map (fun j => (p j).val)
  have good : ∀ q ∈ l, Fits z q := by
    intro q hq
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hq
    exact (p j).property
  simpa [l, Function.comp_def] using tendsto_nhds_unique (h.call l good c) (k.call l good c)

/-- Uniqueness in law in a fixed box family. -/
theorem Canonical.law (h : Canonical F z E) (k : Canonical F z G)
    (f : ({p : Label D I // Fits z p} → ℝ) → ℝ) (cf : Continuous f) :
    E.mean.expect (fun ω => f fun p => value z E p ω) =
      G.mean.expect (fun ω => f fun p => value z G p ω) :=
  (h.same k).comp (fun p => h.continuous _ p.property) (fun p => k.continuous _ p.property) cf

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Build
