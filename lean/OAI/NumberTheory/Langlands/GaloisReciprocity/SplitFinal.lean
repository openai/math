module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backbone.Extra
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Full
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Spine
public import OAI.NumberTheory.Langlands.WeightMonodromy.Spine
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.FieldClaims
public import OAI.NumberTheory.Langlands.LocalWD.Canonical.GeoClosure
public import OAI.NumberTheory.Langlands.Period.Closure

import OAI.NumberTheory.Langlands.ArchGL.Injectivity
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.ScRec.FormalClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.LocalClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.HasStProof
import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SplitCore
import OAI.NumberTheory.Langlands.GaloisReciprocity.SpotlightClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.AcquireClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ReelClosure
import OAI.ArithmeticGeometry.Langlands.Sen.CycloUpperClosure

/-!
Inverse → split trace. Includes comparison inequality, for reuse in Arch.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticGeometry.Langlands GlobalLanglandsGroup

open scoped Period.Canonical LocalWD.Canonical

open Annuli

theorem splitSpine_final [Spine] [_root_.OAI.NumberTheory.Langlands.WeightMonodromy.Spine] [Backbone] [InverseSpine] :
    SplitSpine ∧ ∀ {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid], Probe.FaceBound T.K := by
  have both {B : Base} [B.Valid] (T : _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Tower B) [T.Valid] :
      Probe.FaceBound T.K ∧ SplitTrace T.K := by
    obtain ⟨_, _, guar⟩ := annuli_theorem
    let := ArchGL.haveInjectivity
    let := Sen.cycloUpperAPI
    let := Probe.hasSt T fun K => ScRec.formal K
    let := T.acquire
    let := T.print_factory
    obtain ⟨O⟩ := (inferInstance : Nonempty (Origins T.K))
    obtain ⟨S, ready, play⟩ := T.exists_play
    exact Probe.split_core play (spotlight guar T O S ready)
  exact ⟨⟨fun T _ => (both T).2⟩, fun T _ => (both T).1⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
