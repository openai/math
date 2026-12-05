module

public import OAI.Yamabe.Uhlenbeck.AugmentedDefs
import OAI.Yamabe.Monopole.PrescriptionPullbackBound

namespace OAI

/-! Uniform right-hand-side bound for augmented equations. -/

open Set Filter Topology
open scoped Yamabe.NormedInstances
set_option maxSynthPendingDepth 8

namespace Yamabe.Uhlenbeck.AugmentedEquation
open Monopole Manifolds

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
  [FiniteDimensional ℝ W]
variable {ρ : SpinGaugeGroup →G (W ≃L[ℝ] W)}

omit [FiniteDimensional ℝ E] in
private theorem eq_Fplus {q : AugmentedEquation X W} {B : Bundle X SpinGaugeGroup}
    {z : Configuration X} {y : X → W}
    {x : X} (h : q.res B ρ z y x = 0) :
    q.Fplus B z.A x = (q.add x (z.v x, y x)).1.1 + q.prescription x (z.v x) := by
  unfold res at h
  exact sub_eq_iff_eq_add.mp (congrArg (fun p => p.1.1) (sub_eq_zero.mp h))

omit [FiniteDimensional ℝ E] in
private theorem bound_rhs {q : AugmentedEquation X W} {P : Bundle X SO4} {s : Set X}
    (hq : q.RegularBackgroundOn P ρ s)
    {K : Set X} (hK : IsCompact K) (hKs : K ⊆ s) (C : ℝ) :
    ∃ M, ∀ p ∈ K, ∀ᶠ a in 𝓝[s] p, ∀ v w, ‖v‖ ≤ C → ‖w‖ ≤ C →
      ‖(q.add a (v,w)).1.1 + q.prescription a v‖ ≤ M := by
  obtain ⟨M, hM⟩ := hq.add.exists_bound hK hKs C
  obtain ⟨N, hN⟩ := hq.equation.prescription.exists_bound hK hKs C
  refine ⟨M + N, fun p hp => ?_⟩
  filter_upwards [hM p hp, hN p hp] with a hm hn v w hv hw
  exact (norm_add_le ..).trans <| add_le_add
    ((norm_fst_le _).trans <| (norm_fst_le _).trans (hm (v,w) (max_le hv hw)))
    (hn v hv)

omit [FiniteDimensional ℝ E] in
/-- The self-dual curvature of solutions of an augmented equation is bounded
locally uniformly (including in parameters) where the matter and auxiliary
fields are. All bounds pointwise. -/
public theorem RegularBackgroundOn.exists_Fplus_bound {T : Type} [TopologicalSpace T]
    {q : AugmentedEquation (Param T × X) W} {P : Bundle (Param T × X) SO4} {s : Set (Param T × X)}
    (hq : q.RegularBackgroundOn P ρ s)
    {K : Set (Param T × X)} (hK : IsCompact K) (hKs : K ⊆ s) (C : ℝ) :
    ∃ M, ∀ p ∈ K, ∀ᶠ a in 𝓝[s] p, ∀ B z y, (q.slice a.1).res B ρ z y a.2 = 0 →
      ‖z.v a.2‖ ≤ C → ‖y a.2‖ ≤ C → ‖(q.slice a.1).Fplus B z.A a.2‖ ≤ M := by
  obtain ⟨M, hM⟩ := bound_rhs hq hK hKs C
  refine ⟨M, fun p hp => (hM p hp).mono fun a ha B z y h hv hy => ?_⟩
  rw [eq_Fplus h]
  exact ha _ _ hv hy

end Yamabe.Uhlenbeck.AugmentedEquation

end OAI
