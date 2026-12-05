module
public import OAI.Yamabe.NormedInstances.Basic
public import OAI.Yamabe.Manifolds.Bundle.Connection
public import OAI.Yamabe.Manifolds.BumpExistence
import OAI.Yamabe.Manifolds.Bundle.ConnectionRegularity

namespace OAI

/-!
# Existence of connections

A partition of unity patches local connections by the affine transformation law on potentials.
We work on a regular Manifolds manifold `X` which is Lindelöf and fine (admits bumps);
this applies in particular when `X` is a finite-dimensional second-countable
locally compact Hausdorff plain manifold.
-/

public section

open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Manifolds
open Filter Set Topology

variable {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [RegularModel X ⊤] [HasSmoothBumps ⊤ X] [LindelofSpace X]
  {G : Type*} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {P : Bundle X G}

/-- Local formula for difference between glued field and a reference field. -/
private theorem glue_sub
    {X V ι : Type*} [TopologicalSpace X] [AddCommGroup V] [Module ℝ V]
    (ρ : PartitionOfUnity ι X univ) (A : ι → X → V) (B : X → V) (x : X) :
    ((fun y => ∑ᶠ i, ρ i y • A i y) - B) =ᶠ[𝓝 x]
      (fun y => ∑ i ∈ ρ.fintsupport x, ρ i y • (A i - B) y) := by
  filter_upwards [ρ.eventually_finsupport_subset x] with y hy
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [← Finset.sum_smul, ρ.sum_finsupport' (mem_univ y) hy, one_smul]
  rw [← ρ.sum_finsupport_smul_eq_finsum A]
  refine congrArg (· - _) (Finset.sum_subset hy fun i _ hi => ?_)
  simp only [PartitionOfUnity.mem_finsupport, Function.mem_support, not_not] at hi
  rw [hi, zero_smul]

/-- Extend a connection smooth near a closed set to a global smooth connection. -/
theorem Bundle.Regular.exists_conn_extend (hP : P.Regular ⊤) {A : Connection X G} {K : Set X}
    (hK : IsClosed K) (hA : ∀ x ∈ K, P.SmoothConnectionAt ⊤ A x) :
    ∃ A' : Connection X G, P.SmoothConnection ⊤ A' ∧ ∀ x ∈ K, A' =ᶠ[𝓝 x] A := by
  have localConn (x : X) : ∃ B : Connection X G, P.SmoothConnectionAt ⊤ B x := by
    -- Flat in a local frame.
    have h0 : (1 : Bundle X G).SmoothConnectionWithin ⊤ 0 univ x :=
      Bundle.smoothConnectionWithin_one_iff.mpr Bundle.smoothSectionWithin_zero
    exact ⟨(1 : Bundle X G).gauge P (P.frame x) 0,
      h0.gaugeWithin (mem_univ x) uniqueDiffOnLeaves_univ Bundle.regularWithin_one (hP x) Bundle.smoothFrameWithin_frame.smoothBundleMapWithin⟩
  -- Patch, using only the prescribed connection on K.
  let u (B : Connection X G) := {x | P.SmoothConnectionAt ⊤ B x ∧ (x ∈ K → B = A)}
  have cover (x : X) : ∃ B, u B ∈ 𝓝 x := by
    by_cases hx : x ∈ K
    · use A
      filter_upwards [(hA x hx).eventually (hP x)] with y hy using ⟨hy, fun _ => rfl⟩
    · obtain ⟨B, hB⟩ := localConn x
      use B
      filter_upwards [hB.eventually (hP x), hK.isOpen_compl.mem_nhds hx] with y hy hyK
      exact ⟨hy, fun h => (hyK h).elim⟩
  obtain ⟨ρ, hsm, hsub⟩ := partitionOfUnity ⊤ u cover
  have hs (x : X) (B) (hx : B ∈ ρ.fintsupport x) : P.SmoothConnectionAt ⊤ B x ∧ (x ∈ K → B = A) :=
    hsub B ((ρ.mem_fintsupport_iff x B).mp hx)
  refine ⟨fun y => ∑ᶠ B, ρ B y • B y, ?_, ?_⟩
  · intro x
    obtain ⟨D, hD⟩ := localConn x
    apply hD.of_sub
    refine Bundle.SmoothSectionAt.congr_of_eventuallyEq ?_ (glue_sub ρ id D x)
    exact Bundle.smoothSectionAt_sum fun B hx => ((hs x B hx).1.sub hD).smul (hsm B x)
  · intro x hx
    filter_upwards [glue_sub ρ id A x] with y hy
    apply sub_eq_zero.mp
    refine hy.trans ?_
    apply Finset.sum_eq_zero
    intro B hB
    simp [(hs x B hB).2 hx]

/-- There is a smooth connection. -/
theorem Bundle.Regular.exists_conn (hP : P.Regular ⊤) :
    ∃ A : Connection X G, P.SmoothConnection ⊤ A := by
  obtain ⟨A, hA, -⟩ := hP.exists_conn_extend (A := 0) isClosed_empty (by simp)
  exact ⟨A, hA⟩

/-- The default connection is smooth. -/
theorem Bundle.Regular.smoothConnection_defaultConn (hP : P.Regular ⊤) :
    P.SmoothConnection ⊤ P.defaultConn := by
  exact Classical.epsilon_spec hP.exists_conn

end Yamabe.Manifolds

end

end OAI
