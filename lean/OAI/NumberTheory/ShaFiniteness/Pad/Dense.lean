module

public import OAI.NumberTheory.ShaFiniteness.Pad.Defs

/-!
# Approximation in a local extension
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module

namespace OAI.NumberTheory.ShaFiniteness

variable {p : Nat.Primes}

/-- Approximation in `K ⊔ padQ e` by elements of `K`. -/
theorem padApprox (K : Amb) (e : Pad p) {z : ℂ} (hz : z ∈ K ⊔ padQ e) {r : ℝ} (hr : 0 < r) :
    ∃ y : K, ‖e (y-z)‖ < r := by
  let F := (padRes K e).fieldRange
  let H : IntermediateField ℚ (Cp p) :=
    F.topologicalClosure.toIntermediateField fun x => by
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem _ _
  have hKH : K ⊔ padQ e ≤ H.comap (e.toRingHom.toRatAlgHom) := by
    refine sup_le (fun x hx => ?_) (fun x hx => ?_)
    · change e x ∈ closure (F : Set (Cp p))
      exact subset_closure ⟨⟨x,hx⟩, rfl⟩
    · obtain ⟨y,rfl⟩ := AlgHom.mem_fieldRange.mp hx
      change e (e.symm (algebraMap ℚ_[p.val] (Cp p) y)) ∈ closure (F : Set (Cp p))
      rw [e.apply_symm_apply]
      refine (Padic.denseRange_ratCast _).induction_on y
        (isClosed_closure.preimage (continuous_algebraMap ..)) ?_
      intro q
      rw [map_ratCast]
      exact subset_closure (SubfieldClass.ratCast_mem F q)
  obtain ⟨w,⟨y,rfl⟩,hy⟩ := Metric.mem_closure_iff.mp
    (show e z ∈ closure (F : Set (Cp p)) from hKH hz) r hr
  exact ⟨y, by rw [map_sub, ← dist_eq_norm_sub, dist_comm]; exact hy⟩

end OAI.NumberTheory.ShaFiniteness
