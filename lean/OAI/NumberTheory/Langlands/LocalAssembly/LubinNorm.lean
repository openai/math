module

public import OAI.NumberTheory.Langlands.LubinTower.Level
public import OAI.NumberTheory.Langlands.UnitIndex
public import OAI.NumberTheory.Langlands.LocalAssembly.Formation
public import OAI.NumberTheory.Langlands.ClosureHom.OfIntermediate
import OAI.NumberTheory.Langlands.RingHom.ExplicitTower
import OAI.NumberTheory.Langlands.CFT.Local.Frob

/-!
# Reciprocity at Lubin levels

The norm bound for a primitive extension saturates: the predicted
group has index equal to the degree.
-/

public section
noncomputable section

open Function

namespace OAI.NumberTheory.Langlands.LocalAssembly

open Langlands

open Langlands.LubinTower

section

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

theorem mem_zero (x : Kˣ) :
    x ∈ unitFiltration K 0 ↔ ordInt (x : K) = 0 := by
  rw [mem_unitFiltration_zero, ← ord_eq_zero, ← coe_ordInt x.ne_zero,
    ← WithTop.coe_zero, WithTop.coe_eq_coe]

@[expose] def strip (π : Kˣ) : Kˣ →* Kˣ where
  toFun x := x / π ^ ordInt (x : K)
  map_one' := by simp
  map_mul' x y := by
    rw [Units.val_mul, ordInt_mul x.ne_zero y.ne_zero, zpow_add, div_mul_div_comm]

@[expose] def line (π : Kˣ) (n : ℕ) : Subgroup Kˣ :=
  (unitFiltration K n).comap (strip π)

theorem strip_apply (π x : Kˣ) : strip π x = x / π ^ ordInt (x : K) := rfl

variable {π : Kˣ}

theorem strip_of_mem {x : Kˣ} (h : x ∈ unitFiltration K 0) : strip π x = x := by
  rw [mem_zero] at h
  rw [strip_apply, h, zpow_zero, div_one]

theorem strip_self (h : IsUnif (π : K)) : strip π π = 1 := by
  rw [strip_apply, h.ordInt_eq, zpow_one, div_self']

theorem strip_mem (h : IsUnif (π : K)) (x : Kˣ) :
    strip π x ∈ unitFiltration K 0 := by
  rw [mem_zero, strip_apply]
  change (ordHom K _).toAdd = 0
  rw [map_div, map_zpow, ordHom_apply, ordHom_apply, h.ordInt_eq]
  simp

theorem line_index (h : IsUnif (π : K)) (n : ℕ) :
    (line π (n+1)).index = size K n := by
  let f := (strip π).codRestrict (unitFiltration K 0) (strip_mem h)
  have hs : Surjective f := fun x => ⟨x.val, Subtype.ext (strip_of_mem x.prop)⟩
  exact (((unitFiltration K (n+1)).subgroupOf _).index_comap_of_surjective hs).trans
    (relIndex_unitFiltration_succ K n)

theorem line_pow {x : Kˣ} (h : ∀ n, x ∈ line π n) :
    x = π ^ ordInt (x : K) := by
  suffices strip π x = 1 from div_eq_one.mp this
  by_contra ne
  obtain ⟨n, -, hn⟩ := (nhds_basis_unitFiltration K).mem_iff.mp
    (isOpen_compl_singleton.mem_nhds (show 1 ∈ ({strip π x}ᶜ : Set Kˣ) from Ne.symm ne))
  exact hn (h n) rfl

theorem norm_mem_line {x : ℕ → AlgClosure K} (hx : LubinTower π x) (n : ℕ) (y : (layer x n)ˣ) :
    (algebraMap K (layer x n)).normUnits y ∈ line π (n+1) := by
  let z := Units.mk0 (-point x n) (neg_ne_zero.mpr (hx.isUnif_point n).ne_zero)
  have hz : IsUnif (z : layer x n) := by
    change ord _ (-point x n) = 1
    rw [AddValuation.map_neg, (hx.isUnif_point n).ord_eq]
  have hn : (algebraMap K (layer x n)).normUnits z = π := by
    apply Units.ext
    rw [RingHom.normUnits_val, RingHom.algebraNorm_algebraMap]
    exact hx.norm_neg_point n
  have he : strip π ((algebraMap K (layer x n)).normUnits y) =
      (algebraMap K (layer x n)).normUnits (strip z y) := by
    rw [strip_apply, strip_apply, map_div, map_zpow, hn,
      CFT.Local.ord_normUnits (continuous_algebraMap ..),
      hx.total, Nat.cast_one, one_mul]
  rw [line, Subgroup.mem_comap, he, mem_unitFiltration_iff_norm K (Nat.succ_pos n),
    RingHom.normUnits_val, RingHom.algebraNorm_algebraMap, ← hx.unif.norm_eq]
  exact hx.bound n _ (strip_mem hz y).1

end

open Langlands.WeilAtlas

variable {K : LObj} [IsUltrametricDist K] {π : Kˣ} {x : ℕ → AlgClosure K}

@[expose] def step (x : ℕ → AlgClosure K) (n : ℕ) : Arrow K (pack (layer x n)) :=
  ⟨.ofIntermediate _, continuous_algebraMap K _⟩
theorem range_step (n : ℕ) :
    (step x n).range = (layer x n).fixingSubgroup :=
  ClosureHom.ofIntermediate_range _

open IntermediateField in
theorem mem_step (n : ℕ) (σ : AbsGal K) :
    σ ∈ (step x n).range ↔ σ (x (n+1)) = x (n+1) := by
  rw [range_step, IntermediateField.mem_fixingSubgroup_iff]
  refine ⟨fun h => h _ (point x n).prop, fun h y hy => ?_⟩
  have : σ.toAlgHom.comp (layer x n).val = (layer x n).val := by
    apply adjoin_algHom_ext K
    rintro z rfl
    exact h
  exact DFunLike.congr_fun this ⟨y, hy⟩

variable [CFT.LocalFormation] {B : LObj} {T : Atlas P B} {a : Arrow B K}
  {D : Type} [Group D] [TopologicalSpace D] (p : Pin T a D)

theorem over_step (h : LubinTower π x) (n : ℕ) :
    p.over (step x n) = (line π (n+1)).comap p.cl.toMonoidHom := by
  apply p.over_of_index _ _
  · rintro _ ⟨y, rfl⟩
    exact norm_mem_line h n y
  · change (line π _).index = (algebraMap _ (layer x n)).degree
    rw [line_index h.unif, RingHom.degree_algebraMap, h.finrank_layer]
  · exact (step x n).fin.degree_pos.ne'

theorem fix_iff (h : LubinTower π x) (w) (n : ℕ) :
    p.gal w (x n) = x n ↔ p.cl w ∈ line π n := by
  cases n with
  | zero => exact iff_of_true (by rw [h.zero, map_zero]) (strip_mem h.unif _)
  | succ n =>
    rw [← mem_step]
    change w ∈ p.over _ ↔ _
    rw [over_step p h]; rfl

theorem one_kernel (w) (h : p.gal w = 1) : p.cl w = 1 := by
  let c : Kˣ := p.cl w
  have hv : ordInt (c : K) = 0 := by
    apply Int.cast_injective (α := ZHat)
    rw [Int.cast_zero]
    exact (degree_compat p w).symm.trans (by rw [h, map_one, toAdd_one])
  obtain ⟨x, hx⟩ := exists_tower (isUnif_uniformizer K)
  have hc : ∀ n, c ∈ line (uniformizer K) n :=
    fun n => (fix_iff p hx w n).mp (by rw [h]; rfl)
  exact (line_pow hc).trans (by rw [hv, zpow_zero])

/-- Uniqueness by the norm test. -/
theorem unique (b : D →* Kˣ)
    (hb : ∀ w, ordHom K (b w) = ordHom K (p.cl w))
    (hn : ∀ {L} (f : Arrow K L) w, w ∈ p.over f → b w ∈ f.base.normUnits.range)
    (w) : b w = p.cl w := by
  let c : D →* Kˣ := p.cl.toMonoidHom
  have hu (u) (h : (ordHom K (c u)).toAdd = 1) : b u = c u := by
    let π := c u
    have hπ : IsUnif (π : K) := by
      rw [IsUnif, ← coe_ordInt π.ne_zero, show ordInt (π : K) = 1 from h]
      rfl
    obtain ⟨x, hx⟩ := exists_tower hπ
    have hc : ∀ n, b u ∈ line π n := by
      rintro (_|n)
      · exact strip_mem hπ _
      · have hover : u ∈ p.over (step x n) := by
          rw [over_step p hx]
          change strip π π ∈ unitFiltration K _
          rw [strip_self hπ]
          exact Subgroup.one_mem _
        obtain ⟨y, hy⟩ := hn _ _ hover
        exact hy ▸ norm_mem_line hx n y
    have he : ordInt (b u : K) = 1 := (congrArg Multiplicative.toAdd (hb u)).trans h
    exact (line_pow hc).trans (by rw [he, zpow_one])
  have hs : Surjective c := p.surjective
  obtain ⟨v, hv⟩ := ((ordHom_surjective K).comp hs) (Multiplicative.ofAdd 1)
  change ordHom K (c v) = _ at hv
  have e := hu (w * v ^ (1 - (ordHom K (c w)).toAdd)) (by
    rw [map_mul, map_mul, map_zpow, map_zpow, hv]
    simp)
  rw [map_mul, map_mul, map_zpow, map_zpow, hu v (by rw [hv]; rfl), mul_left_inj] at e
  exact e

end OAI.NumberTheory.Langlands.LocalAssembly
