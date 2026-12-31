module

public import OAI.NumberTheory.Langlands.LatticeModifications.WildSpring.Recoil
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Data.PNat.Basic

/-!
# The tower step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WildSpring

open Polynomial IntermediateField IsUltrametricDist

variable {k K : Type} [Field k] [NormedField K] [Algebra k K]
    [IsUltrametricDist K]

structure Post (k : Type) [Field k] [Algebra k K] (τ : K) where
  t : K
  den : ℕ+
  low : 0 < ‖t‖
  high : ‖t‖ < 1
  depth : ‖t‖ ^ (den : ℕ) = ‖τ‖
  algebraic : IsAlgebraic k⟮τ⟯ t

variable {τ : K}

omit [IsUltrametricDist K] in
lemma root_bounds {x : K} {d : ℕ+} (hd : x ^ (d : ℕ) = τ)
    (h₀ : 0 < ‖τ‖) (h₁ : ‖τ‖ < 1) : 0 < ‖x‖ ∧ ‖x‖ < 1 := by
  rw [← hd, norm_pow] at h₀ h₁
  refine ⟨(norm_nonneg _).lt_of_ne ?_, lt_of_not_ge fun h ↦ h₁.not_ge (one_le_pow₀ h)⟩
  intro he
  rw [← he, zero_pow d.pos.ne'] at h₀
  exact h₀.false

omit [IsUltrametricDist K] in
lemma root_alg {x : K} {d : ℕ+} (hd : x ^ (d : ℕ) = τ) : IsAlgebraic k⟮τ⟯ x := by
  refine .of_pow d.pos ?_
  rw [hd]
  exact isAlgebraic_algebraMap (⟨τ, mem_adjoin_simple_self k τ⟩ : k⟮τ⟯)

namespace Ink

variable (I : Ink k K)
include I

lemma step_alg (p : Post k τ) {z : K} {f : k[X]} (h : aeval z f = p.t) :
    IsAlgebraic k⟮τ⟯ z := by
  have hd : (f.map (algebraMap k k⟮τ⟯)).natDegree ≠ 0 := by
    rw [natDegree_map]
    intro e
    rw [eq_C_of_natDegree_eq_zero e, aeval_C] at h
    have := (I.residue_miss p.high (f.coeff 0)).1
    rw [h, sub_self, norm_zero] at this
    exact p.low.not_ge this
  refine .of_aeval _ hd ?_ ?_
  · rw [mem_nonZeroDivisors_iff_ne_zero, leadingCoeff_ne_zero]
    exact fun he ↦ hd (by rw [he, natDegree_zero])
  · rw [aeval_map_algebraMap, h]
    exact p.algebraic

lemma step_den {L : IntermediateField k K} {u y : K} {d : ℕ+}
    (h₀ : 0 < ‖τ‖) (h₁ : ‖τ‖ < 1)
    (uL : u ∈ L) (hu : 0 < ‖u‖) (hu' : ‖u‖ < 1)
    (hL : ∀ x ∈ L, ‖x‖ < 1 → ‖x‖ ≤ ‖u‖)
    (yL : y ∈ L) (hy : y ^ (d : ℕ) = τ) :
    ∃ e : ℕ+, d ∣ e ∧ ‖u‖ ^ (e : ℕ) = ‖τ‖ := by
  have hy₁ := root_bounds hy h₀ h₁
  obtain ⟨f,hf⟩ := I.digits uL hu hu' hL yL hy₁.2.le hy₁.1
  have fne : f ≠ 0 := by
    intro e
    simp [e] at hf
  obtain ⟨m,hm,-⟩ := I.peak (pow_right_strictAnti₀ hu hu').injective fne
  rw [norm_sub_rev] at hf
  rw [norm_lock hf] at hm
  have pos : 0 < m := Nat.pos_of_ne_zero (by
    intro e
    rw [e, pow_zero] at hm
    exact hy₁.2.ne hm)
  refine ⟨⟨_, Nat.mul_pos pos d.pos⟩, PNat.dvd_iff.mpr (dvd_mul_left _ _), ?_⟩
  change ‖u‖ ^ (m * d.val) = _
  rw [pow_mul, ← hm, ← norm_pow, hy]

lemma step [IsAlgClosed K] (h₀ : 0 < ‖τ‖) (h₁ : ‖τ‖ < 1)
    (p : Post k τ) {x : K} (hx : IsAlgebraic k⟮τ⟯ x) (hx' : ‖x‖ ≤ 1)
    (d : ℕ+) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Post k τ, d ∣ q.den ∧ (∃ f : k[X], aeval q.t f = p.t) ∧
      ∃ g : k[X], ‖x - aeval q.t g‖ < ε := by
  obtain ⟨y,hy⟩ := IsAlgClosed.exists_pow_nat_eq τ d.pos
  let L := IntermediateField.adjoin k⟮τ⟯ ({x,p.t,y} : Set K)
  have : FiniteDimensional k⟮τ⟯ L := by
    apply finiteDimensional_adjoin
    intro z hz
    apply IsAlgebraic.isIntegral
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact hx
    · exact p.algebraic
    · exact root_alg hy
  obtain ⟨u,uL,hu,hu',hL⟩ := I.parameter h₀ h₁ L
  change u ∈ L.restrictScalars k at uL
  have yL : y ∈ L := subset_adjoin _ _ (by simp)
  have xL : x ∈ L := subset_adjoin _ _ (by simp)
  have tL : p.t ∈ L := subset_adjoin _ _ (by simp)
  obtain ⟨e,hde,he⟩ := I.step_den h₀ h₁ uL hu hu' hL yL hy
  obtain ⟨g,hg⟩ := I.digits uL hu hu' hL xL hx' hε
  have ho : IsOpen {z : K | ‖x - aeval z g‖ < ε} :=
    isOpen_lt (continuous_const.sub g.continuous_aeval).norm continuous_const
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp ho u hg
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hδ hu'
  obtain ⟨f,hf⟩ := I.digits uL hu hu' hL tL p.high.le (pow_pos p.low (n+1))
  obtain ⟨z,hz,r,b⟩ := I.recoil p.low p.high (Nat.succ_ne_zero n) hf
  let q : Post k τ := {
    t := z
    den := e
    low := by rwa [r]
    high := by rwa [r]
    depth := by rwa [r]
    algebraic := I.step_alg p hz }
  refine ⟨q,hde,⟨f,hz⟩,g,hball (show z ∈ Metric.ball u δ from ?_)⟩
  rw [Metric.mem_ball, dist_comm, dist_eq_norm]
  exact b.trans ((pow_right_strictAnti₀ hu hu' (Nat.lt_succ_self n)).trans hn)

end Ink

end OAI.NumberTheory.Langlands.LatticeModifications.WildSpring
