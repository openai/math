module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Lease
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Flows

/-!
# Leak certificates at higher stages

Strictness lets us replace the output line in a leak certificate by
a positive one even on refinements.
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open VDivR
variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}

namespace Estate

variable {σ : Type} {E : B.Estate σ}
variable {D : B.Ledger} (p : D.Paid)

include p in
lemma overhead_continuous {X : Type*} [TopologicalSpace X] (d e : B.Fee i)
    {P : X → B.Line i} (h : Pattern P) :
    Continuous (fun x => overhead D i d e (P x)) :=
  continuous_finsetSum _ fun _ _ => (p.honest _).continuous_load h _

include p in
lemma overhead_move (s : B.Policy) (hf : f ∈ B.moves i j) (d e) (P) :
    overhead D j (f.fee d) (f.fee e) (EPicR.pull f.map P) =
      overhead D i d e P := by
  unfold overhead
  rw [Finset.sum_filter, Finset.sum_filter]
  have h := p.load hf P (fun a => if a d < a e then 1 else 0)
  simpa [mul_lt_mul_iff_right₀ (s.positive _), ite_mul] using h

namespace Sound

open LinearAlgebra.Langlands

variable (s : E.Sound)


include p in
lemma promote {P P' : B.Line i} {d e : B.Fee i} {k r : ℝ}
    (hP : P ∈ (B.M i).special.gd.weak)
    (hm : P - P' ∈ (B.M i).special.gd.weak)
    (base : ∃ L, L ∈ (B.M i).special.gd.positive)
    (b : k * overhead D i d e P < r) :
    ∃ Q, Q ∈ (B.M i).special.gd.positive ∧
      Q - P' ∈ (B.M i).special.gd.positive ∧
      k * overhead D i d e Q < r := by
  obtain ⟨L,hL⟩ := base
  have ev : ∀ᶠ t in 𝓝[>] (0:ℝ), k * overhead D i d e (t • L + P) < r := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    have h : Continuous (fun t : ℝ => k * overhead D i d e (t • L + P)) :=
      continuous_const.mul (overhead_continuous p _ _
        (((Pattern.const _).smul continuous_id).add (.const _)))
    exact h.continuousAt.eventually_lt continuousAt_const (by simpa)
  obtain ⟨t, (ht : 0 < t), ht'⟩ := (eventually_mem_nhdsWithin.and ev).exists
  have h := (B.M i).special.gd.positive.smul_mem ht hL
  exact ⟨_, PointedCone.add_mem_algInterior h hP, by
    rw [add_sub_assoc]; exact PointedCone.add_mem_algInterior h hm, ht'⟩

include s p

lemma eventually_leak {x a b r} (h : E.leak D x a b r) :
    ∀ᶠ j in B.skyfilter, ∃ d e P, ∃ k : ℝ,
      B.fee j d = a ∧ B.fee j e = b ∧
      Effective (e-d) ∧
      0 < k ∧ Effective (d + k • scalar _ - e) ∧
      P ∈ (B.M j).special.gd.positive ∧
      P - E.H j x e ∈ (B.M j).special.gd.positive ∧
      B.depth j * k * overhead D j d e P < r := by
  obtain ⟨i,d,e,P,k,rfl,rfl,hde,hk,hed,hP,hm,c⟩ := h
  filter_upwards [B.eventually_below i] with j hj
  obtain ⟨f,hf⟩ := hj
  have n := GD.weak_pull f.map (GD.positive_weak hP)
  have m : EPicR.pull f.map P - E.H j x (f.fee e) ∈ (B.M j).special.gd.weak := by
    rw [← s.pull_H hf, ← map_sub]
    exact GD.weak_pull f.map (GD.positive_weak hm)
  have base : ∃ L, L ∈ (B.M j).special.gd.positive :=
    let ⟨_,_,virt⟩ := (s.transfer hf).relative
    let ⟨_,_,h⟩ := virt hP
    ⟨_,h⟩
  rw [← overhead_move p s.toPolicy hf] at c
  obtain ⟨Q,n',m',c'⟩ := promote p n m base c

  let t := B.depth i * k / B.depth j
  have eqn : t * B.depth j = k * B.depth i := by
    rw [div_mul_cancel₀ _ (s.positive j).ne', mul_comm]
  refine ⟨_,_,Q,t, fee_move hf d, fee_move hf e, ?_,
    div_pos (mul_pos (s.positive _) hk) (s.positive _), ?_, n', m', ?_⟩
  · rwa [← s.fee_le, fee_move hf, fee_move hf, s.fee_le]
  · rw [← s.fee_le, fee_move hf, map_add, fee_move hf, map_smul, fee_scalar]
    rw [← s.fee_le, map_add, map_smul, fee_scalar] at hed
    intro y
    simpa [eqn] using hed y
  · rwa [mul_comm _ t, eqn, mul_comm k]

end Sound
end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
