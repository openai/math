module

public import OAI.NumberTheory.Langlands.NormModulus
public import OAI.NumberTheory.Langlands.ProductFormula
import OAI.NumberTheory.Langlands.ValCompact
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.LinearAlgebra.Dimension.Torsion.Finite

/-!
# The S-unit theorem
-/

public section

noncomputable section

open Filter Topology NumberField
open scoped NNReal RestrictedProduct

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Langlands

variable {K : Type} [Field K] [NumberField K]

variable (s : Set (Place K))

open Set

namespace Idele

/-- Local times (negative logs) on S. -/
def sLog : Idele K →ₜ* Multiplicative (s → ℝ) where
  toFun x := .ofAdd fun v => (localTime _ (x v)).toAdd
  map_one' := by
    change (fun v => _) = (0 : s → ℝ)
    ext; simp; rfl
  map_mul' x y := by
    change (fun v => _) = (_ + _ : s → ℝ)
    ext; simp; rfl
  continuous_toFun := continuous_ofAdd.comp (continuous_pi fun _ =>
    (localTime _).continuous.comp (eval _).continuous)

theorem sLog_apply (x : Idele K) (v) :
    (sLog s x).toAdd v = (localTime _ (x v)).toAdd := by rfl

variable {s}

theorem sum_sLog [Fintype s] (hs : ∀ v : InfinitePlace K, v.toPlace ∈ s)
    {x} (hx : x ∈ level s) : ∑ v, (sLog s x).toAdd v = (time K x).toAdd := by
  rw [time_toAdd, ← Subtype.val_injective.tsum_eq (g := fun v : s => v.val), tsum_fintype]
  · simp [sLog_apply]
  · rintro (v|v) hv
    · by_contra h
      have := (v.mem_ringUnits_iff_modulusUnits _).mp (hx v (fun hv => h ⟨⟨v, hv⟩, rfl⟩))
      exact hv (by simp [localTime_eq, this])
    · exact ⟨⟨v, hs v⟩, rfl⟩

theorem isCompact_level_log [Finite s] (hs : ∀ v : InfinitePlace K, v.toPlace ∈ s)
    {C : Set (s → ℝ)} (hc : IsCompact C) :
    IsCompact {x | x ∈ level s ∧ (sLog s x).toAdd ∈ C} := by
  classical
  let W (v : Place K) := if h : v ∈ s then
      (fun x => (localTime v.Comp x).toAdd) ⁻¹' ((fun f => f ⟨v, h⟩) '' C)
    else (v.ringUnits : Set _)
  have hw : IsCompact {x : Idele K | ∀ v, x v ∈ W v} := by
    refine isCompact_box ?_ ?_
    · intro v
      unfold W
      split
      · exact (isProperMap_localTime v.Comp).isCompact_preimage (hc.image (continuous_apply _))
      · cases v with
        | finite v => exact v.isCompact_ringUnits
        | infinite v => exact False.elim (‹_ ∉ s› (hs v))
    · have : ∀ᶠ v in cofinite, v ∉ s := (finite_coe_iff.mp ‹_›).compl_mem_cofinite
      exact this.mono fun v hv => by simp [W, hv]
  refine hw.of_isClosed_subset ((isClosed_level _).inter (hc.isClosed.preimage
    (continuous_toAdd.comp (sLog s).continuous))) ?_
  rintro x ⟨hx, hlog⟩ v
  unfold W
  split
  · exact ⟨_, hlog, sLog_apply ..⟩
  · exact hx v ‹_›

end Idele

namespace sUnits

open Langlands.Idele

/-- Negative logs of absolute values at places in S. -/
def log : Additive (sUnits s) →+ (s → ℝ) where
  toFun x := (sLog s (principal K x.toMul.val)).toAdd
  map_zero' := by simp
  map_add' _ _ := by simp

theorem log_apply (x) (v) :
    log s x v = (localTime _ (principal K x.toMul.val v.val)).toAdd := by rfl

variable {s} (hs : ∀ v : InfinitePlace K, v.toPlace ∈ s)

theorem log_def (x : Additive (sUnits s)) :
    log s x = (sLog s (principal K x.toMul.val)).toAdd := by rfl

include hs

theorem sum_log [Fintype s] (x) : ∑ v, log s x v = 0 := by
  rw [log_def, sum_sLog hs x.toMul.property, time_principal]; rfl

theorem finite_preimage_log [Finite s] {C : Set (s → ℝ)} (hc : IsCompact C) :
    (log s ⁻¹' C).Finite := by
  have hfin := Adele.finite_preimage_algebraMap
    ((isCompact_level_log hs hc).image Units.continuous_val)
  let f (x : Additive (sUnits s)) := x.toMul.val.val
  have hf : Function.Injective f :=
    fun _ _ h => Additive.toMul.injective (Subtype.ext (Units.ext h))
  exact (hfin.preimage hf.injOn).subset fun x hx =>
    ⟨principal K _, ⟨x.toMul.property, hx⟩, principal_val ..⟩

omit hs in
private theorem log_rank_aux {M E : Type} [AddCommGroup M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (f : M →ₗ[ℤ] E) (hf : ∀ ⦃C⦄, IsCompact C → (f ⁻¹' C).Finite) :
    Module.Finite ℤ M ∧ Module.finrank ℤ M =
      Module.finrank ℝ (Submodule.span ℝ (Set.range f)) := by
  have hd : DiscreteTopology f.range := by
    obtain ⟨C, hc, h⟩ := exists_compact_mem_nhds (0 : E)
    refine discreteTopology_of_isOpen_singleton_zero
      (isOpen_singleton_of_finite_mem_nhds _ (continuous_subtype_val.continuousAt h) ?_)
    exact ((hf hc).image f.rangeRestrict).subset (by rintro ⟨_, x, rfl⟩ hx; exact ⟨x, hx, rfl⟩)
  have : Finite f.ker := finite_coe_iff.mpr (hf isCompact_singleton)
  have hfg : Module.Finite ℤ M :=
    Module.Finite.of_exact (f := f.ker.subtype) (g := f.rangeRestrict)
      (fun x => by simp [Subtype.ext_iff]) (LinearMap.range_eq_top.mp f.range_rangeRestrict)
  refine ⟨hfg, ?_⟩
  have hker : Module.finrank ℤ f.ker = 0 := by
    rw [Module.finrank_eq_zero_iff_isTorsion]
    intro x
    refine ⟨⟨Nat.card f.ker, mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_⟩
    · exact_mod_cast Nat.card_pos.ne'
    · change ((Nat.card f.ker : ℤ) • x) = 0
      let := Fintype.ofFinite f.ker
      rw [Nat.card_eq_fintype_card, natCast_zsmul]
      exact card_nsmul_eq_zero
  rw [← f.ker.finrank_quotient_add_finrank, hker, add_zero, f.quotKerEquivRange.finrank_eq]
  have he : Submodule.span ℤ (Set.range f) = f.range := Submodule.span_eq f.range
  rw [← he]
  exact (Real.finrank_eq_int_finrank_of_discrete (by rwa [he])).symm

theorem finite [Fintype s] : Module.Finite ℤ (Additive (sUnits s)) :=
  (log_rank_aux (log s).toIntLinearMap (fun _ => finite_preimage_log hs)).1

variable [Fintype s]

omit hs in
private theorem span_of_powers {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (V : Submodule ℝ E) (x : E) {C : Set E} (hc : IsCompact C)
    (h : ∀ n : ℕ, ∃ y ∈ C, n • x - y ∈ V) : x ∈ V := by
  have : IsClosed (V : Set E) := V.closed_of_finiteDimensional
  obtain ⟨B, hb⟩ := hc.bddAbove_image V.mkQ.continuous_of_finiteDimensional.norm.continuousOn
  rw [← V.ker_mkQ]
  change _ = 0
  by_contra hne
  obtain ⟨n, hn⟩ := exists_nat_gt (B / ‖V.mkQ x‖)
  obtain ⟨y, hy, hm⟩ := h n
  rw [← V.ker_mkQ, LinearMap.mem_ker, map_sub, sub_eq_zero, map_nsmul] at hm
  have hb' : ‖n • V.mkQ x‖ ≤ B := hb ⟨y, hy, congrArg _ hm.symm⟩
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hb'
  exact hn.not_ge ((le_div_iff₀ (norm_pos_iff.mpr hne)).mpr hb')

omit hs in
private theorem sLog_mem_span {x} (hx : x ∈ level s) (hx' : x ∈ modOne K) :
    (sLog s x).toAdd ∈ Submodule.span ℝ (Set.range (log s)) := by
  have := (isClosed_level s).locallyCompactSpace
  obtain ⟨C, hc, h⟩ := compact_lift_open
    ((IdeleClass.isOpenQuotientMap_mk K).isOpenMap.comp
      (isOpen_level s).isOpenMap_subtype_val)
    ((IdeleClass.isCompact_modOne K).inter_right (IdeleClass.isClosed_level s))
    (by rintro _ ⟨-, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩)
  refine span_of_powers _ _ (hc.image (continuous_toAdd.comp
    ((sLog s).continuous.comp continuous_subtype_val))) fun n => ?_
  obtain ⟨y, hy, he⟩ := h (a := IdeleClass.mk K (x ^ n))
    ⟨(IdeleClass.mk_mem_modOne _).mpr (pow_mem hx' _), IdeleClass.mk_mem_level (pow_mem hx _)⟩
  change IdeleClass.mk K y.val = _ at he
  obtain ⟨u, hu⟩ := (IdeleClass.mk_eq_one (x ^ n / y.val)).mp (by rw [map_div, he, div_self'])
  have : u ∈ sUnits s := by rw [mem_sUnits, hu]; exact div_mem (pow_mem hx _) y.property
  refine ⟨_, ⟨y, hy, rfl⟩, Submodule.subset_span ⟨.ofMul ⟨u, this⟩, ?_⟩⟩
  change (sLog s (principal K u)).toAdd = _
  rw [hu, map_div, map_pow]
  rfl

variable (s) in
/-- The sum functional. -/
def sumLinear : (s → ℝ) →ₗ[ℝ] ℝ where
  toFun x := ∑ v, x v
  map_add' _ _ := Finset.sum_add_distrib
  map_smul' a x := by simp [Finset.mul_sum]

omit hs in
theorem sumLinear_apply (x) : sumLinear s x = ∑ v, x v := by rfl

theorem span_log : Submodule.span ℝ (Set.range (log s)) = (sumLinear s).ker := by
  apply le_antisymm
  · exact Submodule.span_le.mpr (by rintro _ ⟨x, rfl⟩; exact sum_log hs x)
  classical
  let d : ℝ →ₗ[ℝ] (s → ℝ) :=
    (AddMonoidHom.toRealLinearMap (E := ℝ) (F := s → ℝ)
      (MonoidHom.toAdditive ((sLog s).comp (sectionTime K)).toMonoidHom)
      (((sLog s).comp (sectionTime K)).continuous)).toLinearMap
  let P : (s → ℝ) →ₗ[ℝ] (s → ℝ) := LinearMap.id - d.comp (sumLinear s)
  have H (x) (hx : x ∈ level s) :
      P (sLog s x).toAdd ∈ Submodule.span ℝ (Set.range (log s)) := by
    change _ - d (sumLinear s _) ∈ _
    rw [sumLinear_apply, sum_sLog hs hx]
    change ((sLog s x) / sLog s (sectionTime K (time K x))).toAdd ∈ _
    rw [← map_div]
    refine sLog_mem_span (div_mem hx (split_mem_level s _)) ?_
    rw [mem_modOne_iff_time, map_div, time_sectionTime, div_self']
  intro x hx
  have : x = P (∑ v, Pi.single v (x v)) := by
    have he : (∑ v, Pi.single v (x v)) = x := by ext; simp
    simp [he, P, LinearMap.mem_ker.mp hx]
  rw [this, map_sum]
  refine sum_mem fun v _ => ?_
  obtain ⟨a, ha⟩ := NontriviallyNormedField.non_trivial (α := v.val.Comp)
  let u := Units.mk0 a (norm_pos_iff.mp (zero_lt_one.trans ha))
  have hu : (localTime _ u).toAdd ≠ 0 := by
    rw [localTime_norm]
    exact neg_ne_zero.mpr (mul_ne_zero
      (Nat.cast_ne_zero.mpr (absDegree_pos _).ne') (Real.log_pos ha).ne')
  have he : Pi.single v (x v) =
      (x v / (localTime _ u).toAdd) • (sLog s (single v.val u)).toAdd := by
    ext w
    rw [Pi.smul_apply, smul_eq_mul, sLog_apply]
    rcases eq_or_ne w v with rfl|hne
    · rw [Pi.single_eq_same, single_same, div_mul_cancel₀ _ hu]
    · rw [Pi.single_eq_of_ne hne, single_of_ne (mt Subtype.ext hne), map_one, toAdd_one, mul_zero]
  rw [he, map_smul]
  exact Submodule.smul_mem _ _ (H _ ((single_mem_level _).mpr
    fun h => (h v.property).elim))

theorem finrank :
    Module.finrank ℤ (Additive (sUnits s)) = Fintype.card s - 1 := by
  classical
  let v : s := ⟨_, hs Classical.ofNonempty⟩
  have hr : (sumLinear s).range = ⊤ := LinearMap.range_eq_top.mpr (fun x =>
    ⟨Pi.single v x, by simp [sumLinear_apply]⟩)
  have h := (sumLinear s).finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card] at h
  rw [(log_rank_aux (log s).toIntLinearMap (fun _ => finite_preimage_log hs)).2]
  change Module.finrank ℝ (Submodule.span ℝ (Set.range (log s))) = _
  rw [span_log hs]
  omega

end sUnits

variable {L : Type} [Field L] [NumberField L]

theorem Place.degree_map_equiv (e : K ≃+* L) {w : Place L} {v : Place K}
    (h : w.restrict e.toRingHom = v) :
    (map e.toRingHom h).degree = 1 := by
  let := (map e.toRingHom h).toAlgebra
  exact Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr (congr e h).bijective

variable {s} {t : Set (Place L)}

namespace sUnits

theorem log_map (f : K →+* L)
    {x : Additive (sUnits s)} {y : Additive (sUnits t)}
    (h : Units.map f.toMonoidHom x.toMul.val = y.toMul.val)
    {w : t} {v : s} (h' : w.val.restrict f = v.val) :
    log t y w = (Place.map f h').degree • log s x v := by
  rw [log_apply, log_apply, ← h, ← Idele.map_principal, Idele.localTime_map f _ h']
  rfl

theorem log_map_equiv (e : K ≃+* L)
    {x : Additive (sUnits s)} {y : Additive (sUnits t)}
    (h : Units.map e.toRingHom.toMonoidHom x.toMul.val = y.toMul.val)
    {w : t} {v : s} (h' : w.val.restrict e.toRingHom = v.val) :
    log t y w = log s x v := by
  rw [log_map _ h h', Place.degree_map_equiv, one_smul]

end sUnits

theorem mem_sUnits_of_isOfFinOrder {x : Kˣ} (h : IsOfFinOrder x) : x ∈ sUnits s := by
  obtain ⟨n, hn, he⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  rintro (v|v) -
  · rw [v.mem_ringUnits_iff_modulusUnits, ← negLogEquiv.injective.eq_iff, map_one]
    refine (isOfFinOrder_iff_eq_one _).mp (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, ?_⟩)
    rw [← Idele.eval_apply, ← map_pow, ← map_pow, ← map_pow, ← map_pow, he]
    simp
  · exact ⟨trivial, trivial⟩

end OAI.NumberTheory.Langlands
