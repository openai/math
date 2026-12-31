module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Estate.Leak

/-!
# Short tail estimates from a reader mask
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar

variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
open VDivR
variable {σ : Type} {E : B.Estate σ}
variable {D : B.Ledger}
namespace Estate

variable {i : B.I} {f : B.Fee i} {Q : B.Line i}

lemma overhead_step (D : B.Ledger) (d) {h : ℝ} (hh : 0 < h) :
    overhead D i d (d+h • f) Q = overhead D i 0 f Q := by
  simp [overhead,smul_eq_mul,mul_pos_iff_of_pos_left hh]

namespace Sound

variable (s : E.Sound)
include s

lemma step_leak (d : B.Fee i) (lo : 0 ≤ B.fee i f) (hi : B.fee i f ≤ 1)
    {h : ℝ} (hh : 0 < h) (q : Q ∈ (B.M i).special.gd.positive)
    {x} (t : Q - E.H i x (d+h • f) ∈ (B.M i).special.gd.positive)
    {r} (u : overhead D i 0 f Q < r) (c) :
    E.leak D x (addC (B.fee i d) c) (addC (B.fee i d) c + h • B.fee i f) (h * r) := by
  have hp := s.positive i
  let b : B.Fee i := d + (c / B.depth i) • scalar _
  have e : B.fee i b = addC (B.fee i d) c := by
    unfold b
    rw [map_add,map_smul,B.fee_scalar]
    funext z
    exact congrArg (_ + ·) (div_mul_cancel₀ c hp.ne')
  refine ⟨i,b,b+h • f,Q,_,e,by rw [map_add,map_smul,e],?_,div_pos hh hp,?_,q,?_,?_⟩
  · rw [← s.fee_le]
    generalize b = d₀
    rw [map_add,map_smul]
    exact le_add_of_nonneg_right (smul_nonneg hh.le lo)
  · rw [← s.fee_le]
    generalize b = d₀
    rw [map_add,map_add,map_smul,map_smul,fee_scalar]
    refine add_le_add le_rfl (le_trans (smul_le_smul_of_nonneg_left hi hh.le) ?_)
    intro z
    change h * 1 ≤ _
    rw [mul_one]
    exact (div_mul_cancel₀ h hp.ne').symm.le
  · unfold b
    rwa [add_right_comm,H_shift]
  · rw [overhead_step D b hh,mul_div_cancel₀ _ hp.ne']
    exact mul_lt_mul_of_pos_left u hh

variable [Finite σ] (p : D.Paid) {x : σ → ℝ} {d : B.Fee i}
include p

lemma tail_of_positive (base : ∃ L, L ∈ (B.M i).special.gd.positive)
    (weak : E.H i x d ∈ (B.M i).special.gd.weak)
    (lo : 0 ≤ B.fee i f) (hi : B.fee i f ≤ 1) :
    (E.orchard D).Tail x (B.fee i d) (B.fee i f) (overhead D i 0 f (E.H i x d)) := by
  refine ⟨B.fee_mem i f,lo,hi,?_⟩
  intro ε hε
  have pos : 1 * overhead D i 0 f (E.H i x d) < overhead D i 0 f (E.H i x d) + ε := by
    simpa
  obtain ⟨Q,q,u,t⟩ := promote p weak (P' := E.H i x d)
    (by rw [sub_self]; exact (B.M i).special.gd.weak.zero_mem) base pos
  rw [one_mul] at t
  have ev : ∀ᶠ h : ℝ in 𝓝 0, Q - E.H i x (d+h • f) ∈ (B.M i).special.gd.positive :=
    Pattern.eventually ((Pattern.const _).sub ((Pattern.const _).sub
      (((Pattern.const d).add ((Pattern.const f).smul continuous_id)).map (B.M i).cl)))
        (by simpa [H] using u)

  obtain ⟨δ,hδ,e⟩ := Metric.eventually_nhds_iff.mp ev
  refine ⟨δ,hδ,?_⟩
  intro h hh small
  have near : ∀ᶠ y in 𝓝 x, Q - E.H i y (d+h • f) ∈ (B.M i).special.gd.positive :=
    Pattern.eventually ((Pattern.const Q).sub
      (((Pattern.pi continuous_id).map (E.L i)).sub (Pattern.const _)))
      (e (y := h) (by rwa [Real.dist_eq, sub_zero, abs_of_pos hh]))
  filter_upwards [near] with y hy
  exact s.step_leak d lo hi hh q hy t

lemma tail (w : E.wide x)
    (weak : E.H i x d ∈ (B.M i).special.gd.weak)
    (lo : 0 ≤ B.fee i f) (hi : B.fee i f ≤ 1) :
    (E.orchard D).Tail x (B.fee i d) (B.fee i f) (overhead D i 0 f (E.H i x d)) := by
  have := s.neBot
  obtain ⟨j,⟨g,hg⟩,_,e⟩ := ((B.eventually_below i).and (s.eventually_access w)).exists
  rw [← overhead_move p s.toPolicy hg, map_zero, s.pull_H hg,
      ← fee_move hg d, ← fee_move hg f]
  apply s.tail_of_positive p ⟨_,e⟩
  · rw [← s.pull_H hg]
    exact GD.weak_pull _ weak
  · rwa [fee_move hg]
  · rwa [fee_move hg]

end Sound
end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
