module

public import OAI.Yamabe.Manifolds.Bundle.ConnectionFamilies
import OAI.Yamabe.Manifolds.Bundle.ConnectionSlice
import OAI.Yamabe.Manifolds.BundleParametricSections

namespace OAI

/-!
# Families with topological parameter

For purely continuous parameters, a family of connections is the
same as a single connection on the pullback bundle over the product.
-/

public section
namespace Yamabe.Manifolds.Bundle

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

variable {T : Type*} [TopologicalSpace T]
  {X : Type*} [TopologicalSpace X] [Space X]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Model X E]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]

theorem connectionFamilyWithin_param_iff_smoothConnectionWithin
    {P : Bundle X G} {A : Param T → Connection X G}
    {n : ℕ∞} {s : Set X} {p : Param T} {x : X} :
    P.ConnectionFamilyWithin n A s p x ↔
      (P.pull Prod.snd).SmoothConnectionWithin n (fun z => A z.1 z.2) (Prod.snd ⁻¹' s) (p,x) := by
  have h :
      (P.pull Prod.snd).potentialWithin ((P.pull Prod.snd).frame (p,x))
        (fun z => A z.1 z.2) (Prod.snd ⁻¹' s) =
      fun z => P.potentialWithin (P.frame x) (A z.1) s z.2 := by
    funext z
    exact potentialWithin_slice _ _ _ _ z.1 z.2
  unfold ConnectionFamilyWithin SmoothConnectionWithin
  rw [tangentBundle_param, h]
  rfl

end Yamabe.Manifolds.Bundle

end

end OAI
