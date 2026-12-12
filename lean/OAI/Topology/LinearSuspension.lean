import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
The linear suspension of a compact set is the compact image of the map sending `(x, t)` to `((1 - |t|) • x, t)` for `t ∈ [-1, 1]`.
-/

/-! ## Unreduced suspension of a Euclidean set -/

namespace OAI.Topology.LinearSuspension

open Set Function Filter _root_.Topology TopologicalSpace

noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  (A : Set E)

abbrev heightInterval:= Set.Icc (-1:ℝ) 1

def suspensionMap (x : A × heightInterval) : E × ℝ:= ((1-|x.2.val|) • x.1.val,x.2.val)
@[fun_prop] lemma continuous_suspensionMap : Continuous (suspensionMap A):= by unfold suspensionMap; fun_prop

abbrev suspension := range (suspensionMap A)

instance : CompactSpace (↥heightInterval):= isCompact_iff_compactSpace.mp isCompact_Icc
instance [CompactSpace (↥A)] : CompactSpace (↥(suspension A)):=isCompact_iff_compactSpace.mp (isCompact_range (continuous_suspensionMap A))

end

end OAI.Topology.LinearSuspension
