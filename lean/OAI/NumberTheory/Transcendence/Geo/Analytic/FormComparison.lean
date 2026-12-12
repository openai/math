module

public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormDerived
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormResolution
public import OAI.NumberTheory.Transcendence.Geo.Analytic.FormSoft
public import Mathlib.Topology.EMetricSpace.Paracompact
import OAI.NumberTheory.Transcendence.Geo.TopSite.Compute

/-! # Smooth de Rham comparison

We complete the zigzag of natural quasi-isomorphisms

  global smooth forms → derived smooth forms ← derived constant sheaf

on paracompact Hausdorff complex manifolds.

-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Analytic

open Set Topology Filter
open TopologicalSpace (Opens)
open scoped ContDiff

attribute [local irreducible] CxSh.god CxSh.Hom.rg CxSh.Arrow.rg

open TopologicalSpace

namespace Form

variable (X : Type) [TopologicalSpace X] [Plots X]

theorem sh_isGE : (sh X).cx.IsGE 0 :=
  fun x => (stalk x).isGE_zero stalk_nonneg

theorem sh_boundedBelow : (sh X).cx.BoundedBelow := ⟨0,sh_isGE X⟩

theorem augment_qiso [CManifold X] : (augment X).Qiso :=
  (shConst_qiso X).rg

theorem into_qiso_of_paracompact [ParacompactSpace X] [T2Space X] [HasBump X] :
    (into X).Qiso :=
  ((soft X).qiso_intoRsections (sh_boundedBelow X)).comp toGlobal_qiso

theorem into_qiso [MetrizableSpace X] [HasBump X] : (into X).Qiso :=
  letI := metrizableSpaceMetric X
  into_qiso_of_paracompact X

end Form
end OAI.NumberTheory.Transcendence.Analytic
