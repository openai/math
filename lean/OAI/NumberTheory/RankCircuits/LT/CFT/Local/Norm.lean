module

import Mathlib.RepresentationTheory.Homological.GroupCohomology.Hilbert90

public import OAI.NumberTheory.RankCircuits.LT.CFT.Local.Orbit
public import Mathlib.RingTheory.Norm.Basic

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.LT.CFT.Local
open Filter Topology
open scoped Classical

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]

private lemma cocompact [ProperSpace L]
    {P : Subgroup Lˣ} (hp : (P : Set Lˣ) ∈ 𝓝 1)
    (x : Lˣ) (mem : x ∈ P) (hx : 1 < ‖x.val‖) :
    P.index ≠ 0 := by
  let a := ‖x.val‖
  let T := Metric.closedBall (0 : L) a \ Metric.ball 0 1
  let S := Units.val ⁻¹' T
  have c : IsCompact S := by
    rw [Units.isOpenEmbedding_val.isInducing.isCompact_iff,
      Set.image_preimage_eq_of_subset ?_]
    · exact (isCompact_closedBall _ _).diff Metric.isOpen_ball
    · exact fun y hy ↦ ⟨Units.mk0 y (by rintro rfl; exact hy.2 (by simp)), rfl⟩
  have u : Set.univ = QuotientGroup.mk' P '' S := by
    refine Set.Subset.antisymm (fun q _ ↦ ?_) (Set.subset_univ _)
    obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective P q
    obtain ⟨n, l, r⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr y.ne_zero) hx
    refine ⟨y/x^n, ?_, ?_⟩
    · simp only [S, T, Set.mem_preimage, Set.mem_sdiff, Metric.mem_closedBall,
        Metric.mem_ball, dist_zero_right, not_lt, Units.val_div_eq_div_val,
        Units.val_zpow_eq_zpow_val, norm_div, norm_zpow]
      have ha : 0 < a := zero_lt_one.trans hx
      rw [add_comm, zpow_add₀ ha.ne', zpow_one] at r
      exact ⟨(div_le_iff₀ (zpow_pos ha n)).mpr r.le, (one_le_div (zpow_pos ha n)).mpr l⟩
    · rw [map_div, map_zpow,
        show QuotientGroup.mk' P x = 1 from (QuotientGroup.eq_one_iff x).mpr mem, one_zpow, div_one]

  have : CompactSpace (Lˣ ⧸ P) := ⟨u.symm ▸ c.image QuotientGroup.continuous_mk⟩
  have : DiscreteTopology (Lˣ ⧸ P) :=
    QuotientGroup.discreteTopology_iff.mpr (P.isOpen_of_mem_nhds hp)
  have : Finite (Lˣ ⧸ P) := finite_of_compact_of_discrete
  rw [P.index_eq_card]
  exact Nat.card_pos.ne'

open Additive

lemma cyclic [CharZero K] [CompleteSpace K]
    [ProperSpace L] [IsUltrametricDist K] [IsUltrametricDist L]
    (hr : 0 < (NormedSpace.expSeries K L).radius)
    (σ : Gal(L/K)) (gen : ∀ g, g ∈ Subgroup.zpowers σ) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let i := Units.map (algebraMap K L).toMonoidHom
  have hi : Function.Injective i := fun _ _ e ↦
    Units.ext ((algebraMap K L).injective (congrArg Units.val e))
  let N := i.comp (Units.map (Algebra.norm K (S := L)))
  let D := MonoidHom.id _ / Units.map (σ : L →* L)
  have kerD : D.ker = i.range := by
    ext y
    change y / (σ • y) = 1 ↔ ∃ x, i x = y
    rw [div_eq_one, eq_comm]
    constructor
    · intro e
      obtain ⟨x, hx⟩ := (IsGalois.mem_range_algebraMap_iff_fixed y.val).mpr (fun g ↦
        congrArg Units.val (smul_eq_self_of_mem_zpowers (gen g) e))
      exact ⟨Units.mk0 x (fun h ↦ y.ne_zero (by rw [← hx, h, map_zero])), Units.ext hx⟩
    · rintro ⟨x, rfl⟩
      exact Units.ext (σ.commutes x)

  have valD (v : Lˣ) : (D v).val = v.val / σ v.val :=
    Units.val_div_eq_div_val v (σ • v)
  have exactN : N.ker = D.range := by
    ext y
    rw [N.mem_ker, MonoidHom.comp_apply, map_eq_one_iff _ hi]
    constructor
    · intro e
      have : IsCyclic Gal(L/K) := isCyclic_iff_exists_zpowers_eq_top.mpr
        ⟨σ, eq_top_iff.mpr (fun x _ ↦ gen x)⟩
      obtain ⟨v, hv⟩ := groupCohomology.exists_div_of_norm_eq_one gen
        (show Algebra.norm K y.val = 1 from congrArg Units.val e)
      exact ⟨v, Units.ext ((valD v).trans hv)⟩
    · rintro ⟨v, rfl⟩
      change Units.map (Algebra.norm K) (v / (σ • v)) = 1
      rw [map_div, div_eq_one]
      exact Units.ext (Algebra.norm_eq_of_algEquiv σ _).symm

  rw [← Subgroup.relIndex_top_right,
    ← Subgroup.relIndex_map_map_of_injective _ _ hi,
    ← MonoidHom.range_comp, ← MonoidHom.range_eq_map, ← kerD]

  obtain ⟨u, hu⟩ := NormedField.exists_one_lt_norm K
  let v : Kˣ := Units.mk0 u (norm_pos_iff.mp (zero_lt_one.trans hu))
  let x := i v
  have hx : D x = 1 := D.mem_ker.mp (kerD.symm ▸ ⟨_, rfl⟩)
  have hxN : N x = x ^ Module.finrank K L := by
    change i (Units.map (Algebra.norm K) x) = i v ^ _
    rw [← map_pow]
    exact congrArg _ (Units.ext (Algebra.norm_algebraMap ..))
  have hx' : 1 < ‖x.val‖ := by
    change 1 < ‖algebraMap K L u‖
    simpa using hu
  have T : {x : L | ‖x‖ = 1} ∈ 𝓝 1 := by
    filter_upwards [Metric.ball_mem_nhds _ zero_lt_one] with z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have e : ‖z + -1‖ < max ‖z‖ ‖(-1 : L)‖ := lt_max_of_lt_right (by simpa [← sub_eq_add_neg])
    simpa using IsUltrametricDist.norm_eq_of_add_norm_lt_max e
  obtain ⟨A, r, inj, n, small, sync⟩ := orbit hr T
  let U : Subgroup Lˣ := r.range.toSubgroup
  refine norm_index D N exactN ?_ _ Module.finrank_pos.ne' x hx hxN U ?_ ?_ ?_
  · rw [kerD]; exact fun _ ⟨_, e⟩ ↦ ⟨_, e⟩
  · refine dry_regular gen (fun a => toMul (r a))
      (toMul.injective.comp inj) (by simp) (fun _ ↦ .rfl) ?_ ?_
    · intro a
      rw [map_sub, toMul_sub, sync]
      rfl
    · intro a
      have e : N (toMul (r a)) = ∏ g : Gal(L/K), g • toMul (r a) := by
        apply Units.ext
        change _ = Units.coeHom L _
        rw [map_prod]
        exact Algebra.norm_eq_prod_automorphisms K _
      rw [e, map_sum, toMul_sum]
      simp_rw [sync]
  · intro j hj
    obtain ⟨a, h⟩ := hj
    have eq : ‖x.val‖ ^ j = 1 := by
      rw [← norm_zpow, ← Units.val_zpow_eq_zpow_val]
      rw [← show toMul (r a) = x ^ j from h]
      exact small a
    rw [← zpow_zero ‖x.val‖] at eq
    exact (zpow_right_strictMono₀ hx').injective eq
  · apply cocompact _ x _ hx'
    · exact mem_of_superset n (show U ≤ _ from le_sup_left)
    · exact (show Subgroup.zpowers x ≤ _ from le_sup_right) (Subgroup.mem_zpowers x)
