module

public import OAI.NumberTheory.Transcendence.Arith.Place.Relative
import OAI.NumberTheory.Transcendence.Arith.Place.LocalGlobal
import OAI.NumberTheory.Transcendence.Arith.Place.Log
import OAI.NumberTheory.Transcendence.Arith.Herbrand
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.FieldTheory.Galois.NormalBasis
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Non-archimedean local norm index by Herbrand

For completions of a Galois extension of number fields at a finite place, if
the decomposition group is cyclic then the norm subgroup has index equal
to the local degree.

Using exp and a normal basis, we obtain a finite-index lattice which is the
direct product of a regular module and a copy of ℤ. So the result follows
from the cyclic-module calculation in Herbrand.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.CFT

open Function Filter Topology Set
open scoped Classical

public section

lemma field_index_ne_zero {L : Type*} [NormedField L] [ProperSpace L]
    (U : Subgroup Lˣ) (ho : IsOpen (U : Set Lˣ))
    (u : Lˣ) (hu : u ∈ U) (hn : 1 < ‖(u : L)‖) :
    U.index ≠ 0 := by
  let V : Set Lˣ := {x | ‖(x : L)‖ ∈ Icc 1 ‖(u : L)‖}
  have hc : IsCompact V := by
    have e : Units.val '' V = {x : L | ‖x‖ ∈ Icc 1 ‖(u : L)‖} := by
      ext x
      constructor
      · rintro ⟨_,h,rfl⟩; exact h
      · exact fun h ↦ ⟨Units.mk0 x (norm_pos_iff.mp (zero_lt_one.trans_le h.1)), h, rfl⟩
    rw [Units.isEmbedding_val₀.isCompact_iff, e]
    exact (isCompact_closedBall (0 : L) ‖(u : L)‖).of_isClosed_subset
      (isClosed_Icc.preimage continuous_norm)
      (fun _ h ↦ mem_closedBall_zero_iff.mpr h.2)
  let f := QuotientGroup.mk' U
  have := QuotientGroup.discreteTopology_iff.mpr ho
  have : Finite (Lˣ ⧸ U) := by
    have hf : Continuous f := QuotientGroup.continuous_mk
    refine finite_univ_iff.mp ((hc.image hf).finite_of_discrete.subset (fun x _ ↦ ?_))
    obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective U x
    obtain ⟨n,h₁,h₂⟩ := exists_mem_Ico_zpow (norm_pos_iff.mpr x.ne_zero) hn
    have hp := zero_lt_one.trans hn
    refine ⟨x / u^n, ?_, ?_⟩
    · simp only [V, mem_ofPred_eq, Units.val_div_eq_div_val, Units.val_zpow_eq_zpow_val,
        norm_div, norm_zpow]
      rw [zpow_add₀ hp.ne', zpow_one, mul_comm] at h₂
      exact ⟨(one_le_div (zpow_pos hp _)).mpr h₁, (div_le_iff₀ (zpow_pos hp _)).mpr h₂.le⟩
    · have : f u = 1 := (QuotientGroup.eq_one_iff _).mpr hu
      rw [map_div, map_zpow, this, one_zpow, div_one]
  exact (show Nat.card (Lˣ ⧸ U) ≠ 0 from Nat.card_pos.ne')

open MAction

section

variable (K L : Type) [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L] [FiniteDimensional K L] [IsGalois K L]
  [IsCyclic Gal(L/K)] [ProperSpace L]

private lemma of_regular (A : Type) [CommGroup A]
    (j : (Gal(L/K) → A) →* Lˣ)
    (hi : Injective j) (ho : (j.range : Set Lˣ) ∈ 𝓝 1)
    (hn : ∀ x, ‖(j x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, field K L g (j x) = j (perm _ _ A g x)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  obtain ⟨t,ht⟩ := NormedField.exists_one_lt_norm K
  let u : Lˣ := Units.mk0 (algebraMap K L t)
    ((map_ne_zero _).mpr (norm_pos_iff.mp (zero_lt_one.trans ht)))
  have hu : 1 < ‖(u : L)‖ := by simpa [u] using ht
  let f : ((Gal(L/K) → A) × Multiplicative ℤ) →* Lˣ :=
    MonoidHom.mk' (fun x ↦ j x.1 * u ^ x.2.toAdd) (by
      intros; simp [zpow_add, mul_mul_mul_comm])
  obtain ⟨g,hg⟩ := IsCyclic.exists_generator (α := Gal(L/K))
  obtain ⟨ha,hb⟩ := regular Gal(L/K) A hg
  rw [← field_h0,
    ← transfer _ _ hg (H90_prod _ _ ha (H90_Z g)) (field_H90 K L hg) f,
    h0_prod, hb, one_mul, h0_Z, ← Nat.card_eq_fintype_card,
    IsGalois.card_aut_eq_finrank]
  · refine (injective_iff_map_eq_one f).mpr ?_
    rintro ⟨x,n⟩ (e : j x * u ^ n.toAdd = 1)
    have hz : n = 1 := by
      apply Multiplicative.toAdd.injective
      apply (zpow_right_strictMono₀ hu).injective
      simpa [norm_mul, hn] using congrArg (fun y : Lˣ ↦ ‖(y : L)‖) e
    refine Prod.ext (hi ?_) hz
    simpa [hz] using e
  · refine field_index_ne_zero _ (f.range.isOpen_of_mem_nhds (g := 1) ?_) u
      ⟨(1, Multiplicative.ofAdd 1), by simp [f]⟩ hu
    refine mem_of_superset ho ?_
    rintro _ ⟨x,rfl⟩
    exact ⟨(x,1), by simp [f]⟩
  · rintro g ⟨x,n⟩
    have hfix : field K L g u = u := Units.ext (g.commutes t)
    change field K L g (j x * u ^ n.toAdd) = _
    rw [map_mul, map_zpow, hfix, he]
    rfl

lemma nonarch_index [CompleteSpace K]
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (f : L → Lˣ) (r : ℝ) (hr : 0 < r)
    (hf : ∀ x y, ‖x‖ < r → ‖y‖ < r → f (x+y) = f x * f y)
    (hi : InjOn f (Metric.ball 0 r))
    (ho : ∀ t > 0, f '' Metric.ball 0 t ∈ 𝓝 1)
    (hn : ∀ x, ‖x‖ < r → ‖(f x : L)‖ = 1)
    (he : ∀ (g : Gal(L/K)) x, ‖x‖ < r → g (f x) = (f (g x) : L)) :
    (Units.map (Algebra.norm K (S := L))).range.index = Module.finrank K L := by
  let b := IsGalois.normalBasis K L
  let e := b.equivFun.symm.toContinuousLinearEquiv
  obtain ⟨δ,hδ,h⟩ := Metric.mem_nhds_iff.mp (e.continuous.continuousAt (x := 0)
    (by rw [map_zero]; exact Metric.ball_mem_nhds _ hr))
  let A : AddSubgroup K :=
    { carrier := {x | ‖x‖ < δ}
      add_mem' hx hy := (hu _ _).trans_lt (max_lt hx hy)
      zero_mem' := by simp [hδ]
      neg_mem' := by simp }
  let val (x : Gal(L/K) → Multiplicative A) : Gal(L/K) → K :=
    fun g ↦ (x g).toAdd
  have hv (x) : ‖e (val x)‖ < r := by
    rw [← mem_ball_zero_iff]
    apply h
    rw [mem_ball_zero_iff, pi_norm_lt_iff hδ]
    exact fun g ↦ (x g).toAdd.property
  let j := MonoidHom.mk' (fun x ↦ f (e (val x))) (by
    intro x y
    rw [← hf _ _ (hv x) (hv y), ← map_add]; rfl)
  refine of_regular K L _ j ?_ ?_ (fun x ↦ hn _ (hv x)) ?_
  · intro x y hxy
    have w := e.injective
      (hi (mem_ball_zero_iff.mpr (hv x)) (mem_ball_zero_iff.mpr (hv y)) hxy)
    exact funext (fun g ↦ Multiplicative.toAdd.injective (Subtype.ext (congrFun w g)))
  · obtain ⟨t,ht,hsub⟩ := Metric.mem_nhds_iff.mp
      (e.symm.continuous.continuousAt (x := 0) (by rw [map_zero]; exact Metric.ball_mem_nhds _ hδ))
    refine mem_of_superset (ho t ht) ?_
    rintro _ ⟨y,hy,rfl⟩
    have hy' := hsub hy
    rw [mem_preimage, mem_ball_zero_iff, pi_norm_lt_iff hδ] at hy'
    exact ⟨fun g ↦ Multiplicative.ofAdd ⟨_,hy' g⟩, congrArg f (e.apply_symm_apply y)⟩
  · intro g x
    have m (a) : g (b a) = b (g*a) := by
      unfold b
      rw [IsGalois.normalBasis_apply a, IsGalois.normalBasis_apply (g*a)]
      rfl
    have w : g (e (val x)) = e (val (perm _ _ _ g x)) := by
      change g (b.equivFun.symm _) = b.equivFun.symm _
      rw [b.equivFun_symm_apply, b.equivFun_symm_apply, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun a ↦ by simp [val, m, perm_apply])
    apply Units.ext
    change g (f (e (val x))) = _
    rw [he g _ (hv x), w]
    rfl

end

open Place

variable {K L : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  {v : FinPlace K} {w : FinPlace L}

/-- Local norms at finite places form an open subgroup. -/
lemma open_fin_norm {i : K →+* L} (h : (fin w).comap i = fin v) :
    IsOpen ((normMap h).range : Set (fin v).Completionˣ) := by
  have ho : IsOpen ((powMonoidHom (α := (fin v).Completionˣ) ((fin w).relDeg i)).range :
      Set (fin v).Completionˣ) :=
    v.isOpen_pow_range ((fin w).relDeg_pos i).ne'
  refine Subgroup.isOpen_mono ?_ ho
  rintro _ ⟨x,rfl⟩
  exact ⟨mapUnits h x, normMap_mapUnits h x⟩

variable [Algebra K L] [IsGalois K L]

lemma index_fin_norm
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))] :
    (normMap h).range.index = (fin w).relDeg (algebraMap K L) := by
  let := mapAlgebra _ h
  have := mapAlgebra_finite _ h
  have := mapAlgebra_isGalois h
  obtain ⟨f,r,hr,hf,hi,ho,he⟩ := w.exists_small_equivariant_exp
  have : IsCyclic Gal((fin w).Completion/(fin v).Completion) :=
    isCyclic_of_surjective _ (stabilizerEquiv h).surjective
  rw [← finrank_eq h]
  refine nonarch_index _ _ IsUltrametricDist.norm_add_le_max f r hr hf hi ho
    (fun x hx ↦ (he x hx (RingHom.id _) isometry_id).2) ?_
  intro g x hx
  obtain ⟨a,rfl⟩ := (stabilizerEquiv h).surjective g
  exact (he x hx _ (map_isometry _ (stabilizer_comap a))).1

open Subgroup

lemma norm_iff_unram_of_isCyclic
    (h : (fin w).comap (algebraMap K L) = fin v)
    [IsCyclic (MulAction.stabilizer Gal(L/K) (fin w))]
    (he : w.relE (algebraMap K L) = 1) (x : (fin v).Completionˣ) :
    x ∈ (normMap h).range ↔ (w.relF (algebraMap K L) : ℤ) ∣ v.ord x := by
  let f := w.relF (algebraMap K L)
  let H := (powMonoidHom f).range.comap v.ordHom
  have mem (y) : y ∈ H ↔ (f : ℤ) ∣ v.ord y := by
    change (∃ z : ℤ, f • z = v.ord y) ↔ _
    simp [dvd_def, @eq_comm _ _ (v.ord y)]
  have hle : (normMap h).range ≤ H := by
    rintro _ ⟨y,rfl⟩
    rw [mem, FinPlace.ord_normMap]
    exact dvd_mul_right _ _
  have hs : Surjective v.ordHom := fun x ↦ v.ord_surjective x.toAdd
  have hr := relIndex_mul_index hle
  rw [index_fin_norm, FinPlace.relDeg_fin, he, one_mul,
    index_comap_of_surjective _ hs, index_pow_Z] at hr
  have hge : H ≤ (normMap h).range := by
    rw [← relIndex_eq_one]
    exact mul_right_cancel₀ (w.relF_pos (algebraMap K L)).ne'
      (hr.trans (one_mul _).symm)
  rw [le_antisymm hle hge]
  exact mem _

end
end OAI.NumberTheory.Transcendence.Arith.CFT
