module

public import OAI.NumberTheory.Langlands.HilbRep.HilbertAPI
import OAI.NumberTheory.Langlands.Profile.MeanOps
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

/-!
# Finite copies imply fullness

Suppose a time group representation sits inside a larger one, and can
replicate finite configurations of the larger. If it has Bessel detectors
near the identity, it already fills the larger. This lets us prove fullness
using renewal, without having to pin down the vectors returned by renewal.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open Filter Topology
open scoped InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (V : HilbRep (TimeGroup G))

attribute [local instance] InnerProductSpace.complexToReal

/-- Bessel profiles with small supports. -/
def BesselNet : Prop :=
  ∀ U ∈ 𝓝 (1 : TimeGroup G), ∃ (p : Profile G) (r : ℝ),
    0 < p.mass ∧ Function.support p ⊆ U ∧ V.Bessel p r

/-- Replication of finite real Gram data. -/
def CopiesBundles {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (σ : TimeGroup G → E → E) : Prop :=
  ∀ (n : ℕ) (a : Fin n → E), ∃ b : Fin n → V, ∀ i j z,
    ⟪σ z (a i), a j⟫_ℝ = ⟪V.ρ z (b i), b j⟫_ℝ

variable {V}

lemma BesselNet.detect (h : V.BesselNet) {x : V} (hx : x ≠ 0) :
    ∃ (p : Profile G) (r : ℝ), V.Bessel p r ∧ 0 < ⟪p.mean V x,x⟫_ℝ := by
  let I := {U // U ∈ 𝓝 (1 : TimeGroup G)}
  have : Nonempty I := ⟨⟨_,univ_mem⟩⟩
  have : IsCodirectedOrder I := ⟨fun a b =>
    ⟨⟨_,inter_mem a.2 b.2⟩, Set.inter_subset_left, Set.inter_subset_right⟩⟩
  choose p r hp hs hb using fun i : I => h _ i.2
  have ht := Profile.tendsto_mean V (l := atBot) p (Eventually.of_forall hp)
    (fun U hU => (eventually_le_atBot (⟨U,hU⟩ : I)).mono fun i hi =>
      (hs i).trans hi) x
  obtain ⟨i,hi⟩ := ((ht.inner tendsto_const_nhds).eventually
    (lt_mem_nhds (real_inner_self_pos.mpr hx))).exists
  change 0 < ⟪_,x⟫_ℝ at hi
  rw [real_inner_smul_left] at hi
  exact ⟨_,_,hb i,pos_of_mul_pos_right hi (inv_pos.mpr (hp i)).le⟩

open _root_.MeasureTheory

lemma mean_coeff (p : Profile G) {x y : V}
    (h : ∀ z, ⟪V.ρ z x,x⟫_ℝ = ⟪V.ρ z y,y⟫_ℝ) :
    ⟪p.mean V x,x⟫_ℝ = ⟪p.mean V y,y⟫_ℝ := by
  rw [real_inner_comm x, real_inner_comm y, p.mean_apply, p.mean_apply]
  change innerSL ℝ x _ = innerSL ℝ y _
  rw [← (innerSL ℝ x).integral_comp_comm (p.mean_integrable V x),
    ← (innerSL ℝ y).integral_comp_comm (p.mean_integrable V y)]
  apply integral_congr_ae
  exact Eventually.of_forall fun i => by
    simp only [innerSL_apply_apply, real_inner_smul_right]
    rw [real_inner_comm _ x, h, real_inner_comm _ y]

lemma BesselNet.no_repeat (h : V.BesselNet) (d : TimeGroup G → ℝ)
    (hex : ∀ n, ∃ a : Fin n → V, Orthonormal ℝ a ∧
      ∀ i z, ⟪V.ρ z (a i),a i⟫_ℝ = d z) : False := by
  obtain ⟨b,hb,hb'⟩ := hex 1
  obtain ⟨p,r,hbess,hp⟩ := h.detect (hb.ne_zero 0)
  let s := ⟪p.mean V (b 0), b 0⟫_ℝ
  have hp' : 0 < s ^ 2 := sq_pos_of_pos hp
  obtain ⟨n,hn⟩ := exists_nat_gt (4*r/s^2)
  obtain ⟨a,ha,ha'⟩ := hex n
  refine ((div_lt_iff₀ hp').mp hn).not_ge ?_
  rw [show (n:ℝ) * s^2 = ∑ _ : Fin n, s^2 by simp]
  refine (Finset.sum_le_sum fun i _ => ?_).trans (hbess ha)
  refine pow_le_pow_left₀ hp.le ?_ _
  calc
    _ = ⟪p.mean V (a i), a i⟫_ℝ := mean_coeff _ (by intro; rw [hb',ha'])
    _ ≤ _ := by
      simpa only [ha.norm_eq_one, mul_one] using real_inner_le_norm (p.mean V (a i)) (a i)

/-- Fullness of an equivariant embedding under finite replication. -/
theorem CopiesBundles.surjective {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {σ : TimeGroup G → E → E}
    (h : V.CopiesBundles σ) (one : ∀ x, σ 1 x = x)
    (j : V →ₗᵢ[ℝ] E) (hj : ∀ z x, σ z (j x) = j (V.ρ z x))
    (hb : V.BesselNet) :
    Function.Surjective j := by
  have : CompleteSpace j.range := j.isometry.isClosedEmbedding.isClosed_range.completeSpace_coe
  apply LinearMap.range_eq_top.mp
  rw [← Submodule.orthogonal_eq_bot_iff]
  by_contra hc
  obtain ⟨y,hy,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hc
  let x := ‖y‖⁻¹ • y
  have normx : ‖x‖ = 1 := by simp [x, norm_smul, hne]
  have hjx v : ⟪j v,x⟫_ℝ = 0 := by
    rw [real_inner_smul_right, hy (j v) ⟨v,rfl⟩, mul_zero]
  have hxj v : ⟪x,j v⟫_ℝ = 0 := by rw [real_inner_comm, hjx]
  apply hb.no_repeat (fun z => ⟪σ z x,x⟫_ℝ)
  intro n
  induction n with
  | zero =>
    exact ⟨0, orthonormal_iff_ite.mpr (fun i => i.elim0), fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨a,ha,ha'⟩ := ih
    obtain ⟨b,hb⟩ := h _ (Fin.cons x (fun i => j (a i)))
    refine ⟨b, orthonormal_iff_ite.mpr (fun i k => ?_), fun i z => ?_⟩
    · have he := hb i k 1
      rw [one, map_one, one_apply_eq_self] at he
      rw [← he]
      clear he
      induction i using Fin.cases <;> induction k using Fin.cases
      · simp [normx]
      · simp [hxj]; exact Ne.symm (Fin.succ_ne_zero _)
      · simp [hjx]
      · simp [j.inner_map_map, orthonormal_iff_ite.mp ha]
    · rw [← hb]
      induction i using Fin.cases
      · rw [Fin.cons_zero]
      · rw [Fin.cons_succ, hj, j.inner_map_map, ha']
