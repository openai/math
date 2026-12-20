module

public import OAI.NumberTheory.RankCircuits.LT.Kernel.Swing

public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Kernel

open XL.Auto GL2 Filter Topology MeasureTheory

variable {K : Type} [Field K] [NumberField K] {s : ℝ}

local notation "G" => GL2 (Ade K)

open scoped Pointwise

/-- The nth rung. -/
@[expose] def rung (K : Type) [Field K] [NumberField K] (s : ℝ) (n : ℕ) :
    GL2 (Ade K) := diagA (Ade.dial K s ^ n)

/-- Growth rate of a sheet up the tower, tested on every compact. -/
structure Tempo (s : ℝ) (A : Amp G) (r : ℝ) : Prop where
  pos : 0 < r
  bound (C : Set G) (hC : IsCompact C) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n, ∀ x ∈ C, ∀ y,
      ‖sheet s A (rung K s n * x) y‖ ≤ M * r ^ n

/-- A set contains at most N points of each orbit. -/
private def Thin (s : ℝ) (C : Set G) (N : ℕ) : Prop :=
  ∀ y, ∃ L : Finset (Latch K), L.card ≤ N ∧ ∀ γ, wall K s γ * y ∈ C → γ ∈ L

/-- Thicken a window by finitely many right translates. -/
private lemma thicken (s : ℝ) {C U : Set G} (hU : U ∈ 𝓝 (1 : G)) (hC : IsCompact C) :
    ∃ m : ℕ, 0 < m ∧ ∀ (E : Set G) (N : ℕ),
      Thin s (E * U) N → Thin s (E * C) (m * N) := by
  classical
  obtain ⟨F,-,cover⟩ := hC.elim_nhds_subcover (fun x => (· * x⁻¹) ⁻¹' U)
    (fun x _ => (continuous_id'.mul continuous_const).continuousAt (by simpa))
  refine ⟨F.card+1,Nat.succ_pos _,fun E N h y => ?_⟩
  choose L hL hit using fun x => h (y * x⁻¹)
  refine ⟨F.biUnion L, (Finset.card_biUnion_le_card_mul _ _ _ (fun x _ => hL x)).trans
    (Nat.mul_le_mul_right _ (Nat.le_succ _)), ?_⟩
  rintro γ ⟨e,he,c,hc,eq⟩
  obtain ⟨x,hx,hc'⟩ := Set.mem_iUnion₂.mp (cover hc)
  refine Finset.mem_biUnion.mpr ⟨x,hx,hit x γ ?_⟩
  beta_reduce at eq
  rw [← mul_assoc, ← eq, mul_assoc]
  exact Set.mul_mem_mul he hc'

variable (s) [Fact (0 < s)]

private lemma compact_thin {U : Set G} (hU : IsCompact U) :
    ∃ N, Thin s U N := by
  classical
  have h := (slab K s).discrete (hU.mul hU.inv)
  refine ⟨h.toFinset.card,fun y => ?_⟩
  by_cases e : ∃ γ, wall K s γ * y ∈ U
  · obtain ⟨γ,hγ⟩ := e
    refine ⟨h.toFinset.image (· * γ), Finset.card_image_le, fun δ hδ =>
      Finset.mem_image.mpr ⟨δ * γ⁻¹, h.mem_toFinset.mpr
        ⟨_, hδ, _, Set.inv_mem_inv.mpr hγ, ?_⟩, inv_mul_cancel_right ..⟩⟩
    beta_reduce
    rw [map_mul, map_inv]
    group
  · exact ⟨∅,by simp,fun γ hγ => (e ⟨γ,hγ⟩).elim⟩

lemma tempo (A : Amp G) : ∃ r, Tempo s A r := by
  obtain ⟨U,hU,near⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨N,hN⟩ := compact_thin s hU
  let E (n : ℕ) : Set G := {rung K s n}
  obtain ⟨m,hm,h⟩ := thicken s near
    (show IsCompact (E 1 * U) from isCompact_singleton.mul hU)
  have grow n : Thin s (E n * U) (m^n * N) := by
    induction n with
    | zero =>
      rw [show E 0 = 1 from by simp [E, rung]; rfl, pow_zero, one_mul, one_mul]
      exact hN
    | succ n ih =>
      have e : E (n+1) = E n * E 1 := by
        simp [E, rung, pow_succ]
      rw [e, mul_assoc, pow_succ', mul_assoc]
      exact h _ _ ih
  obtain ⟨b,hb⟩ := A.compact_kernel.exists_bound_of_continuous A.continuous_kernel
  have b0 : 0 ≤ b := (norm_nonneg _).trans (hb 1)
  refine ⟨m, by exact_mod_cast hm, fun C hC => ?_⟩
  obtain ⟨d,-,k⟩ := thicken s near (hC.mul A.compact_kernel)
  refine ⟨b*d*N, by positivity, fun n x hx y => ?_⟩
  obtain ⟨L,hL,hit⟩ := k _ _ (grow n) y
  unfold sheet kernel
  rw [tsum_eq_sum (s := L)]
  · refine (norm_sum_le_of_le _ (n := fun _ => b) (fun _ _ => hb _)).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hL) b0).trans ?_
    push_cast
    exact le_of_eq (by ring)
  · intro γ hγ
    by_contra ne
    refine hγ (hit γ ⟨_, rfl, _, Set.mul_mem_mul hx (subset_tsupport _ ne), ?_⟩)
    beta_reduce
    group

variable {s} {A : Amp (GL2 (Ade K))} {r : ℝ}

lemma Tempo.soft (p : Tempo s A r) (h : r ≤ 1) (a : A.Smooth) :
    Soft s A := by
  obtain ⟨C,hC,rep⟩ := (slab K s).siegel
  obtain ⟨M,hM,b⟩ := p.bound C hC
  refine ⟨a,M,fun x y => ?_⟩
  obtain ⟨γ,n,c,hc,rfl⟩ := rep x
  rw [mul_assoc, show sheet s A (wall K s γ * _) y = _ from sheet_col s A y γ _]
  exact (b n c hc y).trans (mul_le_of_le_one_right hM (pow_le_one₀ p.pos.le h))

end OAI.NumberTheory.RankCircuits.LT.Kernel
