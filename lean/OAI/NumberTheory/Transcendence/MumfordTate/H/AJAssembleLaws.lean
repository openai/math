module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJModelSolver
public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJSolubility
public import OAI.NumberTheory.Transcendence.MumfordTate.G.Ready
public import OAI.NumberTheory.Transcendence.MumfordTate.E.MeasureOrbitDefs
public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density

/-! # Assembly of the AJ laws for geometric cohomology -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

/-- Common realization satisfying the indicated properties. -/
def SysReadyExists : Prop :=
  ∃ pp : Deep.PP, SysFacts pp ∧ pp.Ready

theorem Laws.assemblyStep [Geo.Mixed] [RealizationKit]
    (he : SysReadyExists) (hi : G.EstablishedInputs)
    (hc : G.EstablishedComparison) (ho : E.EtOrbitTheorem) (hs : Solubility) :
    Laws := by
  obtain ⟨pp,_,_⟩ := he
  have hr := pp.established
  exact Laws.of_soluble pp
    (hs _ _ _ (hi _ _ hr).1 (hc _ _ hr)
      (ho _ _ hr.toGeoClosed hr.measures) (hi _ _ hr).2)

open CategoryTheory AlgebraicGeometry

/-- Any projective scheme over a field gives a `SchFT` (corroboration). -/
lemma projective_sft {X S : Scheme.{0}} (f : X ⟶ S) [IsProjective f] : IsSFT f :=
  have := IsProjective.isProper f
  {}

/-- Applicability of `Cell.sn_single_mem_F` to the complement (corroboration). -/
lemma compactify_compl [Resolution] {k : Type} [Field k] [NumberField k]
    (X : SchFT k) [Smooth X.π] [IsProjective X.π] (Z : TopologicalSpace.Closeds X.X) :
    ∃ B : SNC k, B.U = X.complSub Z ∧ IsDominant B.j.hom := by
  let j := X.complImm Z
  have : IsQuasiProjective (X.complSub Z).π := by
    obtain ⟨ι, _, g, hg⟩ := IsProjective.embedding (f := X.π)
    refine ⟨⟨ι, ‹_›, j.hom ≫ g, ?_⟩, inferInstance⟩
    rw [← j.over, ← Limits.prod.comp_lift]
    infer_instance
  have : Smooth (X.complSub Z).π := by rw [← (X.complImm Z).over]; infer_instance
  exact SnPair.compactify _

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
