module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.FieldClaims
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ArchConclusion

/-!
Weak → archimedean. Also uses the comparison inequality from the Split stage.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open scoped Period.Canonical LocalWD.Canonical

theorem archSpine_final [_root_.OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.Spine] [Backbone] [WeakSpine]
    (face : ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], Probe.FaceBound T.K) :
    ArchSpine := by
  refine { toWeakSpine := inferInstance, archMatch := ?_ }
  intro B _ T _
  let := face T
  refine Probe.archMatch_of_faceBound T.K fun ℓ h => ?_
  let p : Nat.Primes := ⟨ℓ, h.out⟩
  obtain ⟨E, _, _, -, split, -⟩ := FreshTheorem.exists_fresh {p} Set.finite_empty
  exact ⟨_, _, _, split p (Finset.mem_singleton_self p)⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
