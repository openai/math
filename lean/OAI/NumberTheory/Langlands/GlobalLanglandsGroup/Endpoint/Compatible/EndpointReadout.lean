module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint.Endpoints
public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Dictionary
public import OAI.NumberTheory.Langlands.Param.FiniteDefs
import OAI.NumberTheory.Langlands.Param.Detector
import OAI.NumberTheory.Langlands.Clebsch
import OAI.NumberTheory.Langlands.Param.Rigidity

/-!
# Reading geometric poles

Given a match x ↔ X, geometric L-factors against unitary
supercuspidal probes show that
1. x is tempered, using strictness (pu:deduction);
2. all the matches factor through a dictionary for unitary
   supercuspidals (cf. loc:injection).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint

open BZ Param WeilDegree
open scoped Classical

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]

/-- Local matches and compatibility at real poles. -/
public structure Compatible (N : ℕ∞) (R : Irr K → Param (W × SU2) → Prop) : Prop where
  rank {x X} : R x X → x.rank ≤ N
  unitary {x X} : R x X → x.rep.Unitarizable
  geom {x X} : R x X → X.Unitary
  dim {x X} : R x X → X.dim = x.rank
  bound {x X} : R x X → Strict x
  probe (σ : UPCusp K) : σ.rank ≤ N → ∃ Y, R σ.toIrr Y
  cmp {x X} {σ : UPCusp K} {Y} : R x X → R σ.toIrr Y → ∀ t : ℝ,
    edge x σ t = (X * Y.dual).eulerRoots.count ((q W : ℂ)^(t : ℂ))

namespace Compatible

variable {N : ℕ∞} {R : Irr K → Param (W × SU2) → Prop} (C : Compatible N R)
  {x : Irr K} {X Y : Param (W × SU2)} {σ : UPCusp K}

include C

lemma half_integer (hx : R x X) (hy : R σ.toIrr Y) {t} (ht : 0 < edge x σ t) :
    ∃ k, tip k = t := by
  by_contra he
  have hu := (C.geom hx).mul (C.geom hy).dual
  rw [C.cmp hx hy, hu.count_eulerRoots_zero t (fun k e ↦ he ⟨k, e.symm⟩)] at ht
  exact lt_irrefl _ ht

/-- At a spin tip, the endpoint count comparison reads a Hom dimension. -/
lemma hom (hx : R x X) (hy : R σ.toIrr Y) (h : ℕ) :
    ((1 : Param W).sp h * Y).homDim X = x.blocks.count (centered σ h) := by
  have hu := (C.geom hx).mul (C.geom hy).dual
  rw [← edge_tip (C.bound hx), C.cmp hx hy, tip]
  push_cast
  rw [hu.count_eulerRoots,
    ((simple_sp ..).mpr simple_one).mult_eq_homDim, homDim_mul_left, mul_comm X]

variable [Classification K]

public lemma tempered (hx : R x X) : x.Tempered := by
  refine tempered_of_half (C.unitary hx) (C.bound hx) ?_
  intro σ hr t ht
  have small : σ.rank ≤ x.rank := by omega
  obtain ⟨Y, hy⟩ := C.probe σ ((Nat.cast_le.mpr small).trans (C.rank hx))
  exact C.half_integer hx hy ht

lemma small (hx : R x X) {a} (ha : a ∈ x.blocks) : a.base.rank ≤ N :=
  (Nat.cast_le.mpr (base_rank_le ha)).trans (C.rank hx)

lemma le_blocks {y} (hx : R x X) (hy : R y X) : x.blocks ≤ y.blocks := by
  refine Multiset.le_iff_count.mpr fun a ↦ ?_
  by_cases ha : a ∈ x.blocks
  · obtain ⟨Z, hz⟩ := C.probe _ (C.small hx ha)
    rw [← centered_of_exp (C.tempered hx a ha), ← C.hom hx hz, ← C.hom hy hz]
  · rw [Multiset.count_eq_zero.mpr ha]
    exact Nat.zero_le _

lemma detect {y} (hx : R x X) (hy : R y X) : x = y :=
  Irr.blocks_injective (le_antisymm (C.le_blocks hx hy) (C.le_blocks hy hx))

lemma hom_probe (hx : R σ.toIrr X) (hy : R σ.toIrr Y) : Y.homDim X = 1 := by
  have h := C.hom hx hy 0
  rwa [one_sp_zero, one_mul, blocks_probe, Multiset.count_singleton, ite_eq_left rfl] at h

lemma simple (hx : R σ.toIrr X) : X.Simple :=
  simple_iff_homDim.mpr (C.hom_probe hx hx)

lemma unique (hx : R σ.toIrr X) (hy : R σ.toIrr Y) : X = Y := by
  by_contra hd
  have h := C.hom_probe hy hx
  rw [(C.simple hx).homDim (C.simple hy), ite_eq_right hd] at h
  contradiction

/-- The h = 2 representation (trivial Weil part) cannot occur in the
endomorphisms since there's no pole at −1; so the probe has spin zero. -/
lemma shape (hx : R σ.toIrr X) :
    ∃ M : Param W, M.Simple ∧ M.Unitary ∧ X = M.sp 0 := by
  obtain ⟨M, k, hm, rfl⟩ := (C.simple hx).exists_sp
  have : k = 0 := by
    by_contra hn
    have hd : centered σ 2 ≠ centered σ 0 := fun e ↦
      (by decide : (2 : ℕ) ≠ 0) (congrArg Seg.ht e)
    have h := C.hom hx hx 2
    rw [blocks_probe, Multiset.count_singleton, ite_eq_right hd,
      homDim_comm, homDim_sp, multSp_sp_mul_sp, ite_eq_left (by omega),
      one_mul, simple_iff_homDim.mp hm] at h
    contradiction
  subst k
  exact ⟨M, hm, (unitary_sp ..).mp (C.geom hx), rfl⟩

lemma label (σ : UPCusp K) :
    ∃ M : Param W, σ.rank ≤ N → M.Simple ∧ M.Unitary ∧ R σ.toIrr (M.sp 0) := by
  by_cases hσ : σ.rank ≤ N
  · obtain ⟨Y, hy⟩ := C.probe σ hσ
    obtain ⟨M, hm, hu, rfl⟩ := C.shape hy
    exact ⟨M, fun _ ↦ ⟨hm, hu, hy⟩⟩
  · exact ⟨0, fun h ↦ (hσ h).elim⟩

section evaluation

variable {M : UPCusp K → Param W}
  (hM : ∀ σ : UPCusp K, σ.rank ≤ N →
    (M σ).Simple ∧ (M σ).Unitary ∧ R σ.toIrr ((M σ).sp 0))

include hM

omit [Classification K] in
lemma label_dim (hσ : σ.rank ≤ N) : (M σ).dim = σ.rank := by
  simpa only [dim_sp, Nat.zero_add, mul_one] using C.dim (hM _ hσ).2.2

lemma label_inj {τ : UPCusp K} (hσ : σ.rank ≤ N) (hτ : τ.rank ≤ N)
    (e : M σ = M τ) : σ = τ :=
  UPCusp.ext (C.detect (hM σ hσ).2.2 (by rw [e]; exact (hM τ hτ).2.2))

lemma le_factors (hx : R x X) :
    (x.blocks.map fun a ↦ (M a.base).sp a.ht) ≤ X.factors := by
  let f (a : Seg K) := (M a.base).sp a.ht
  have hc {a} (ha : a ∈ x.blocks) := centered_of_exp (C.tempered hx a ha)
  have inj : Set.InjOn f {a | a ∈ x.blocks} := by
    intro a ha b hb e
    obtain ⟨e₁, e₂⟩ := (sp_inj _ _ (hM _ (C.small hx ha)).1.ne_zero).mp e
    rw [← hc ha, ← hc hb, e₂, C.label_inj hM (C.small hx ha) (C.small hx hb) e₁]
  change x.blocks.map f ≤ _
  refine Multiset.le_iff_count.mpr fun B ↦ ?_
  by_cases hb : B ∈ x.blocks.map f
  · obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hb
    have hl := hM _ (C.small hx ha)
    have h := C.hom hx hl.2.2 a.ht
    rw [hc ha, mul_comm, sp_zero_mul_sp, mul_one] at h
    rw [Multiset.count_map_eq_count f _ inj _ ha, ← mult_eq_count, ← h,
      ((simple_sp ..).mpr hl.1).mult_eq_homDim]
  · rw [Multiset.count_eq_zero.mpr hb]
    exact Nat.zero_le _

lemma eval (hx : R x X) :
    X = (x.blocks.map fun a ↦ (M a.base).sp a.ht).sum := by
  symm
  apply eq_of_le_of_dim_le
  · obtain ⟨t, ht⟩ := exists_add_of_le (C.le_factors hM hx)
    rw [← X.sum_factors, ht, Multiset.sum_add]
    exact self_le_add_right _ _
  · rw [C.dim hx, ← x.sum_blocks_rank, dim_multiset_sum, Multiset.map_map]
    refine le_of_eq (congrArg Multiset.sum (Multiset.map_congr rfl (fun a ha ↦ ?_)))
    change (a.ht + 1) * a.base.rank = ((M a.base).sp a.ht).dim
    rw [dim_sp, C.label_dim hM (C.small hx ha), mul_comm]

end evaluation

public theorem dictionary : ∃ M, Dictionary N R M := by
  choose M hM using C.label
  exact ⟨M, {
    simple := fun _ h ↦ (hM _ h).1
    unitary := fun _ h ↦ (hM _ h).2.1
    dim := fun _ ↦ C.label_dim hM
    inj := C.label_inj hM
    single := fun h ↦ C.unique h (hM _ (C.rank h)).2.2
    tempered := C.tempered
    eval := C.eval hM
    detect := C.detect
  }⟩

end Compatible

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Endpoint
