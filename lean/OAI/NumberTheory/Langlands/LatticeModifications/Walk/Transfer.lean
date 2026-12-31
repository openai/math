module

public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Heat.Linked.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.Walk.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Energy transfer, quantitative version

P4, comparison of activities; third-martingale
comparison in windows as there. A deterministic bound on the total
window widths, together with our pathwise slope/ordinary sandwich,
removes the need for fourth moments.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Walk

open Combinatorics.Langlands

open Node Heat Function

/-- Per-level data. Two processes in a common window, and
a third martingale almost touching both from below at the root.
Widths and errors are in raw rank units on the torsion side. -/
structure Window (f g : Node → ℝ) (width error : ℝ) : Prop where
  abs_le (w) : |f w - g w| ≤ width
  contact : ∃ z, Harmonic z ∧
    (∀ w, z w - error ≤ f w) ∧ (∀ w, z w - error ≤ g w) ∧
    f root ≤ z root + error ∧ g root ≤ z root + error

variable {L M : Type*} [Lattice L] [BoundedOrder L] [Lattice M] [BoundedOrder M]

/-- Velocity process normalized by top rank. -/
def activity (H : Heat M) (σ : RankFn M) (v : M → ℝ) (G : State M)
    (w : Node) : ℝ :=
  (H.states.run w G).tr v / σ ⊤

variable {S : L ≃o L} {ρ : RankFn L} {F : State L}
  {T : M ≃o M} {σ : RankFn M} {G₀ : State M}

structure Bridge (S : L ≃o L) (ρ : RankFn L) (F : State L)
    (T : M ≃o M) (σ : RankFn M) (G₀ : State M) (k W ε : ℝ) : Prop where
  k_pos : 0 < k
  bot : ρ ⊥ = 0
  bot' : σ ⊥ = 0
  top : k * ρ ⊤ = σ ⊤
  pos : 0 < σ ⊤
  pres (x) : ρ (S x) = ρ x
  pres' (x) : σ (T x) = σ x
  cover : ∃ width error : ℤ → ℝ, HasFiniteSupport width ∧ HasFiniteSupport error ∧
    (∑ᶠ i, width i) ≤ W * σ ⊤ ∧ (∑ᶠ i, error i) ≤ ε * σ ⊤ ∧
    ∀ i, Window (fun w => k * ρ ((ord S).run w (F i)))
      (fun w => σ ((ord T).run w (G₀ i))) (width i) (error i)

namespace Bridge
variable {k W ε : ℝ} (b : Bridge S ρ F T σ G₀ k W ε)
include b

lemma tr_diff (f : State L) (g : State M) :
    k * f.tr ρ - g.tr σ = ∑ᶠ i, (k * ρ (f i) - σ (g i)) := by
  rw [State.tr, State.tr, mul_finsum, ← finsum_sub_distrib _ (g.finite_sub ..)]
  · apply finsum_congr
    intro i
    rw [mul_sub, State.ref_apply, State.ref_apply]
    split_ifs
    · rw [b.top]; abel
    · rw [b.bot, b.bot', mul_zero, sub_zero, sub_zero]
  · apply (f.finite_sub State.ref ρ).subset
    intro i hi hi'
    apply hi
    change ρ (f i) - ρ (State.ref i) = 0 at hi'
    exact mul_eq_zero_of_right _ hi'

lemma ave_sq_le (n : ℕ) :
    ave n (fun w => (k * ((ord S).states.run w F).tr ρ -
      ((ord T).states.run w G₀).tr σ)^2) ≤ 4 * W * ε * (σ ⊤)^2 := by
  obtain ⟨r,e,hr,he,hr',he',hw⟩ := b.cover
  let s := (Set.Finite.union hr he).toFinset
  have hrs : support r ⊆ ↑s := by
    simp only [s,Set.Finite.coe_toFinset]; exact Set.subset_union_left
  have hes : support e ⊆ ↑s := by
    simp only [s,Set.Finite.coe_toFinset]; exact Set.subset_union_right
  rw [finsum_eq_sum_of_support_subset _ hrs] at hr'
  rw [finsum_eq_sum_of_support_subset _ hes] at he'
  let f i w := k * ρ ((ord S).run w (F i))
  let g i w := σ ((ord T).run w (G₀ i))
  let d i w := |f i w - g i w|
  let X w := k * ((ord S).states.run w F).tr ρ - ((ord T).states.run w G₀).tr σ
  change ave n (fun w => (X w)^2) ≤ _
  have hx w : |X w| ≤ ∑ i ∈ s, d i w := by
    simp only [X, b.tr_diff, states_run_apply]
    rw [finsum_eq_sum_of_support_subset _ (s := s)]
    · exact Finset.abs_sum_le_sum_abs _ _
    · intro i hi
      exact hrs ((abs_pos.mpr hi).trans_le ((hw i).abs_le w)).ne'
  have hx' w : |X w| ≤ W * σ ⊤ :=
    (hx w).trans ((Finset.sum_le_sum fun i _ => (hw i).abs_le w).trans hr')
  have hW := (abs_nonneg _).trans (hx' root)
  calc
    _ ≤ ave n (fun w => (W * σ ⊤) * ∑ i ∈ s, d i w) := by
      refine ave_mono _ fun w _ => ?_
      rw [← sq_abs, sq]
      exact mul_le_mul (hx' w) (hx w) (abs_nonneg _) hW
    _ ≤ (W * σ ⊤) * ∑ i ∈ s, 4 * e i := by
      rw [ave_mul, ave_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hW
      obtain ⟨z,hz,h₁,h₂,h₃,h₄⟩ := (hw i).contact
      exact Harmonic.ave_abs_sub_le n ((ord_moves b.pres _).smul k).harmonic
        (ord_moves b.pres' _).harmonic hz h₁ h₂ h₃ h₄
    _ ≤ (W * σ ⊤) * (4 * (ε * σ ⊤)) := by rw [← Finset.mul_sum]; gcongr
    _ = _ := by ring

omit b in
private lemma four (x y z t : ℝ) : (x+y+z+t)^2 ≤ 4*(x^2+y^2+z^2+t^2) := by
  linarith [sq_nonneg (x+y-(z+t)), sq_nonneg (x-y), sq_nonneg (z-t)]

/-- Transfer of energy lower bounds (from generic ordinary heat
to torsion slope heat) with explicit losses. -/
lemma transfer {H : Heat M} {v : M → ℝ} {G : State M} {c : ℤ}
    (ha : H.Active σ v) (hl : H.Linked T)
    (hg : H.states.up G ≤ G₀.shift c) (hg₀ : H.states.up G₀ ≤ G.shift c)
    (n : ℕ) :
    energy n (activity (ord S) ρ (boundary S ρ) F) ≤
      4 * (4 * W * ε + (c : ℝ)^2 + (G.tr v / σ ⊤)^2 + energy n (activity H σ v G)) := by
  let x w := ((ord S).states.run w F).tr ρ / ρ ⊤
  let y w := ((ord T).states.run w G₀).tr σ / σ ⊤
  let z w := (H.states.run w G).tr σ / σ ⊤
  let C := G.tr v / σ ⊤
  let u := activity H σ v G
  let t := integralV u
  have hxy : ave n (fun w => (x w - y w)^2) ≤ 4 * W * ε := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos b.pos)
    refine le_trans ?_ (b.ave_sq_le n)
    rw [mul_comm, ← ave_mul]
    refine ave_mono _ fun w _ => ?_
    rw [← mul_pow, mul_sub]
    dsimp [x,y]
    rw [mul_div_cancel₀ _ b.pos.ne', ← b.top, mul_assoc,
      mul_div_cancel₀ _ (right_ne_zero_of_mul (b.top.trans_ne b.pos.ne'))]
  have hyz w : |y w - z w| ≤ c := by
    have h := State.abs_tr_sub_le_shift σ (hl.run_shift' hg₀ w) (hl.run_shift hg w)
    rw [b.bot', sub_zero] at h
    dsimp [y,z]
    rwa [← sub_div, abs_div, abs_of_pos b.pos, div_le_iff₀ b.pos]
  have hzt w : |z w - z root - t w| ≤ C := by
    have ha' := ha.states.div_const b.pos.le
    exact (ha'.error w G).trans (sub_le_self _ (ha'.nonneg _))
  have hm : Moves x (activity (ord S) ρ (boundary S ρ) F) :=
    (ord_states_moves b.pres F).div_const _
  calc
    _ ≤ ave n (fun w => (x w - z root)^2) := by
      rw [(hm.sub_const (z root)).energy_eq]
      exact sub_le_self _ (sq_nonneg _)
    _ ≤ ave n (fun w => 4 * ((x w - y w)^2 + (c : ℝ)^2 + C^2 + (t w)^2)) := by
      refine ave_mono _ fun w _ => ?_
      rw [show x w - z root = x w - y w + (y w - z w) + (z w - z root - t w) + t w by ring]
      refine (four ..).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      exact add_le_add (add_le_add (add_le_add le_rfl
        (sq_le_sq.mpr ((hyz w).trans (le_abs_self _))))
        (sq_le_sq.mpr ((hzt w).trans (le_abs_self _)))) le_rfl
    _ ≤ _ := by
      dsimp only [t,u,C]
      rw [ave_mul, ave_add, ave_add, ave_add, integralV_energy, ave_const, ave_const]
      gcongr

end Bridge
end OAI.NumberTheory.Langlands.LatticeModifications.Walk
