module

public import OAI.NumberTheory.Transcendence.Deep.Artin.Arch
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiLocalExactness
public import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.FiberExactness
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.BettiEvaluation
import OAI.NumberTheory.Transcendence.IteratedPeriods.Etale.AdicTransport

/-!
# From Betti to étale exactness

Comparison of cohomology classes on the probe transfers both the lift
and the zero-class tests to étale cohomology.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.Etale

open AlgebraicGeometry CategoryTheory Cell Arch
variable {K : Type} [Field K] {s : (Sp K).pt ℂ} {X : SchFT K}

attribute [local irreducible] Along.pullHet Et.pull CxSh.god CxSh.sectionCx

variable {x : X.pt s} {A : Cell (SFT X.X)}

lemma PointedEtaleNeighborhood.map_include_eq (t : PointedEtaleNeighborhood x) :
    t.f.hom.pt (includeComplexFiber t.Y t.y) = includeComplexFiber X x :=
  (t.w _).trans t.pt

noncomputable abbrev PointedEtaleNeighborhood.geomLift (t : PointedEtaleNeighborhood x) :
    (toGeomPt (includeComplexFiber X x)).Lift t.f.hom :=
  ⟨_, congrArg Scheme.pt.hom t.map_include_eq⟩

theorem BettiLocalExactness.fiberExactness [ArtinKit] [IsAlgClosed K] {m : ℕ} [NeZero m] {i : ℤ}
    (h : BettiLocalExactness A (ZMod m) i x) : FiberExactness A m i (toGeomPt (includeComplexFiber X x)) := by
  constructor
  · intro a
    obtain ⟨t,b,e⟩ := h.lift (A.relEB _ _ _ a)
    have w (z) : t.f.hom.pt (includeComplexFiber t.Y z) = t.d z := t.w z
    obtain ⟨c,p⟩ := BettiEvaluation.exists_etale_of_probe ((A.bc _).probePull _ _ w b)
    refine ⟨.of t.f.hom,t.geomLift,c,(bijective_relEB ..).1
      (((A.isCart_bc _).bijective_pullB _ _ t.map_include_eq).1 ?_)⟩
    exact ((A.isCart_bc _).relEB_germ t.geomLift (pt_idC _) t.map_include_eq c).trans
      ((p.eval_eq t.y).symm.trans
        (((A.bc _).evB_probePull _ _ w _ rfl t.pt t.map_include_eq b).trans (congrArg _ e)))
  · intro a ha
    obtain ⟨b,p⟩ := BettiEvaluation.exists_matchesEtale s a
    have hb : A.evB _ _ _ x rfl b = 0 := by
      rw [p.eval_eq x]
      apply ((A.isCart_bc _).bijective_pullB _ _ (pt_idC _)).1
      rw [map_zero, ← Along.EB_pullHet]
      exact (congrArg _ ha).trans (map_zero _)
    obtain ⟨t,e⟩ := h.kill b hb
    have h' := p.pull (q := t.f) t.w (A.bc _)
    rw [e, map_zero] at h'
    exact ⟨.of t.f.hom,t.geomLift,h'.eq_zero⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods.Etale
