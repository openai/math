module

public import OAI.NumberTheory.Transcendence.Arith.Local.Adic
public import OAI.NumberTheory.Transcendence.Arith.Local.Place
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.Topology.Algebra.Group.SubmonoidClosure
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Inertia and Frobenius

We prove existence of geometric Frobenius and the fact that it
generates the decomposition group modulo inertia. The key input
is surjectivity onto the residue Galois group, via lifting roots
of unity and infinite Galois theory; we also compute the index
after passage to the residue Galois group.

See headers `Local.Basic`, `Local.Action` for scoped instances.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Local

open IntermediateField IsLocalRing Filter
open scoped Topology


/-! ### Residue action -/

variable (p : ℕ) [Fact p.Prime]

theorem smul_res_algebraMap {F : Type*} [NormedField F]
    [IsUltrametricDist F] [NormedAlgebra F (Qpbar p)] (g : GQp p)
    (h : ∀ x : F, g (algebraMap F (Qpbar p) x) = algebraMap F (Qpbar p) x)
    (x : res F) :
    g • algebraMap (res F) (res (Qpbar p)) x =
      algebraMap (res F) (res (Qpbar p)) x := by
  obtain ⟨x, rfl⟩ := residue_surjective x
  rw [ResidueField.algebraMap_residue, ← ResidueField.residue_smul]
  exact congrArg (residue _) (Subtype.ext (h x))

abbrev ResidueGal := Gal((res (Qpbar p))/(res ℚ_[p]))

/-- Residue action as a homomorphism. -/
def residueAction : GQp p →* ResidueGal p where
  toFun g :=
    { MulSemiringAction.toRingEquiv _ _ g with
      commutes' := smul_res_algebraMap p g (g.commutes) }
  map_one' := AlgEquiv.ext (fun x => one_smul (GQp p) x)
  map_mul' g h := AlgEquiv.ext (mul_smul g h)

@[fun_prop]
theorem continuous_residueAction : Continuous (residueAction p) :=
  continuous_krull_iff.mpr fun x _ g => eventually_smul_res g x

theorem ker_residueAction : (residueAction p).ker = inertia p := by
  ext g
  rw [MonoidHom.mem_ker, AlgEquiv.ext_iff, mem_inertia]
  rfl

-- Cache to avoid potentially expensive topology instance searches.
scoped instance : T2Space (ResidueGal p) := krullTopology_t2

scoped instance : IsAlgClosure (res ℚ_[p]) (res (Qpbar p)) :=
  ⟨inferInstance, inferInstance⟩

scoped instance : IsGalois (res ℚ_[p]) (res (Qpbar p)) := ⟨⟩

variable {p}

theorem residueAction_apply (g : GQp p) (x : res (Qpbar p)) :
    residueAction p g x = g • x := rfl

variable (F : IntermediateField ℚ_[p] (Qpbar p))

/-- The residue field of F, as an intermediate field. -/
def residueImage : IntermediateField (res ℚ_[p]) (res (Qpbar p)) :=
  (IsScalarTower.toAlgHom (res ℚ_[p]) (res F) (res (Qpbar p))).fieldRange

theorem mem_residueImage {x : res (Qpbar p)} :
    x ∈ residueImage F ↔ ∃ y, algebraMap (res F) (res (Qpbar p)) y = x :=
  Iff.rfl

/-- Equivalence between `res F` and its image. -/
def residueImageEquiv : res F ≃ₐ[res ℚ_[p]] residueImage F :=
  AlgHom.equivFieldRange _

theorem residueImage_eq_fixedField :
    residueImage F = fixedField (F.fixingSubgroup.map (residueAction p)) := by
  apply le_antisymm
  · rintro x ⟨y, rfl⟩
    refine (mem_fixedField_iff ..).mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    exact smul_res_algebraMap p g
      (fun z : F => (F.mem_fixingSubgroup_iff g).mp hg z z.prop) y
  · intro x hx
    obtain rfl | h0 := eq_or_ne x 0
    · exact zero_mem _
    obtain ⟨n, y, hn, hy, rfl⟩ := exists_teich_res p h0
    have hF : (y : Qpbar p) ∈ F := by
      rw [← InfiniteGalois.fixedField_fixingSubgroup F, mem_fixedField_iff]
      intro g hg
      suffices g • y = y from congrArg Subtype.val this
      apply root_of_unity_ext ((isUnit_natCast p _ n).mpr hn) _ hy
      · rw [ResidueField.residue_smul]
        exact (mem_fixedField_iff ..).mp hx _ ⟨g, hg, rfl⟩
      · rw [← smul_pow', hy, smul_one]
    let z : integers F := ⟨⟨y, hF⟩, y.prop⟩
    exact (mem_residueImage _).mpr ⟨residue _ z, ResidueField.algebraMap_residue ..⟩

theorem map_fixingSubgroup_residueAction :
    F.fixingSubgroup.map (residueAction p) = (residueImage F).fixingSubgroup := by
  rw [residueImage_eq_fixedField]
  exact (InfiniteGalois.fixingSubgroup_fixedField
    ⟨_, ((InfiniteGalois.fixingSubgroup_isClosed F).isCompact.image (continuous_residueAction p)).isClosed⟩).symm

theorem finrank_residueImage :
    Module.finrank (res ℚ_[p]) (residueImage F) =
      Module.finrank (res ℚ_[p]) (res F) :=
  (residueImageEquiv F).symm.toLinearEquiv.finrank_eq

variable (p) in
@[simp]
theorem residueImage_bot :
    residueImage (⊥ : IntermediateField ℚ_[p] (Qpbar p)) = ⊥ := by
  rw [← IntermediateField.finrank_eq_one_iff, finrank_residueImage]
  exact le_antisymm
    ((finrank_res_le ..).trans (IntermediateField.finrank_eq_one_iff.mpr rfl).le)
    Module.finrank_pos

variable (p) in
theorem residueAction_surjective : Function.Surjective (residueAction p) := by
  intro σ
  obtain ⟨g, -, hg⟩ : σ ∈ (⊤ : Subgroup (GQp p)).map (residueAction p) := by
    rw [← fixingSubgroup_bot, map_fixingSubgroup_residueAction, residueImage_bot, fixingSubgroup_bot]
    trivial
  exact ⟨g, hg⟩

theorem index_fixingSubgroup_sup_inertia :
    (F.fixingSubgroup ⊔ inertia p).index = Module.finrank (res ℚ_[p]) (res F) := by
  rw [← ker_residueAction, ← Subgroup.comap_map_eq,
    Subgroup.index_comap_of_surjective _ (residueAction_surjective p),
    map_fixingSubgroup_residueAction, ← finrank_eq_fixingSubgroup_index, finrank_residueImage]

/-! ### Frobenius existence -/

theorem exists_geoFrob_mem_fixingSubgroup [Finite (res F)] :
    ∃ g ∈ F.fixingSubgroup, IsGeoFrob g (localResCard F) := by
  let := Fintype.ofFinite (res F)
  have : Algebra.IsAlgebraic (res F) (res (Qpbar p)) :=
    Algebra.IsAlgebraic.tower_top (K := res ℚ_[p]) _
  let φ := FiniteField.frobeniusAlgEquivOfAlgebraic (res F) (res (Qpbar p))
  obtain ⟨g, hg, hφ⟩ : φ.symm.restrictScalars (res ℚ_[p]) ∈
      F.fixingSubgroup.map (residueAction p) := by
    rw [map_fixingSubgroup_residueAction, IntermediateField.mem_fixingSubgroup_iff]
    rintro _ ⟨y, rfl⟩
    exact φ.symm.commutes y
  refine ⟨g, hg, isGeoFrob_iff_res.mpr fun x => ?_⟩
  rw [← residueAction_apply, hφ, localResCard, Nat.card_eq_fintype_card]
  exact φ.apply_symm_apply x

variable (K : IntermediateField ℚ ℂ) (ι : qbar →+* Qpbar p)

theorem exists_geoFrobAt [NumberField K] : ∃ g, IsGeoFrobAt K ι g := by
  simpa only [IsGeoFrobAt, resCard, fixingSubgroup_localField] using exists_geoFrob_mem_fixingSubgroup (localField K ι)

theorem exists_geoFrobK [NumberField K] : ∃ σ, IsGeoFrobK K ι σ :=
  let ⟨g, hg⟩ := exists_geoFrobAt K ι
  ⟨resK K ι ⟨g, hg.1⟩, g, hg, rfl⟩

variable (p) in
theorem exists_geoFrob : ∃ g : GQp p, IsGeoFrob g p := by
  simpa only [isGeoFrobAt_bot] using exists_geoFrobAt ⊥ (p := p) (Classical.arbitrary _)

/-! ### Frobenius generation -/

open Polynomial in
theorem pow_card_eq_iff {k L : Type*} [Field k] [Field L] [Finite k]
    (f : k →+* L) (x : L) : x ^ Nat.card k = x ↔ ∃ y, f y = x := by
  constructor
  · intro h
    exact splits_X_pow_nat_card_sub_X.mem_range_of_isRoot
      (FiniteField.X_pow_card_sub_X_ne_zero _ Finite.one_lt_card)
      (i := f) (by simp [IsRoot, h])
  · rintro ⟨y, rfl⟩
    let := Fintype.ofFinite k
    rw [← map_pow, Nat.card_eq_fintype_card, FiniteField.pow_card]

theorem pow_card_eq_iff_mem_residueImage [Finite (res F)] (x : res (Qpbar p)) :
    x ^ localResCard F = x ↔ x ∈ residueImage F :=
  pow_card_eq_iff (algebraMap (res F) (res (Qpbar p))) x

variable {K ι}

/-- Frobenius together with inertia topologically generates the
local Galois group: a closed subgroup containing both also contains
that group. -/
theorem fixingSubgroup_le_of_geoFrob [Finite (res F)]
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : inertia p ⊓ F.fixingSubgroup ≤ H) {g : GQp p}
    (hg : IsGeoFrob g (localResCard F)) (hF : g ∈ F.fixingSubgroup) (h : g ∈ H) :
    F.fixingSubgroup ≤ H := by
  let J := (H ⊓ F.fixingSubgroup).map (residueAction p)
  have hJ : IsClosed (J : Set (ResidueGal p)) :=
    ((hH.inter (InfiniteGalois.fixingSubgroup_isClosed F)).isCompact.image
      (continuous_residueAction p)).isClosed
  have le : fixedField J ≤ residueImage F := by
    intro x hx
    have hx' : g • x = x :=
      (mem_fixedField_iff ..).mp hx _ ⟨g, ⟨h, hF⟩, rfl⟩
    apply (pow_card_eq_iff_mem_residueImage F _).mp
    simpa only [hx'] using hg.res_eq x
  have le' : F.fixingSubgroup.map (residueAction p) ≤ J := by
    rw [map_fixingSubgroup_residueAction]
    exact (fixingSubgroup_antitone le).trans
      (InfiniteGalois.fixingSubgroup_fixedField ⟨_, hJ⟩).le
  intro x hx
  obtain ⟨y, ⟨hy, hyF⟩, he⟩ := le' (Subgroup.mem_map_of_mem _ hx)
  rw [← mul_inv_cancel_left y x]
  refine H.mul_mem hy (hi ⟨?_, F.fixingSubgroup.mul_mem (F.fixingSubgroup.inv_mem hyF) hx⟩)
  change y⁻¹ * x ∈ inertia p
  rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.localGal_le [NumberField K] {g : GQp p}
    (hg : IsGeoFrobAt K ι g)
    (H : Subgroup (GQp p)) (hH : IsClosed (H : Set (GQp p)))
    (hi : localInertia K ι ≤ H) (h : g ∈ H) :
    localGal K ι ≤ H := by
  rw [← fixingSubgroup_localField]
  exact fixingSubgroup_le_of_geoFrob _ H hH (by rwa [fixingSubgroup_localField]) hg.2
    (by rw [fixingSubgroup_localField]; exact hg.1) h

theorem IsGeoFrobAt.factor [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    ∃ y ∈ closure (Set.range fun n : ℕ => g ^ n),
      ∃ i ∈ localInertia K ι, y * i = x := by
  let Z := (Subgroup.zpowers g).topologicalClosure
  let ρ := residueAction p
  have hZ : IsClosed (Z : Set (GQp p)) := Subgroup.isClosed_topologicalClosure _
  have le : localGal K ι ≤ (Z.map ρ).comap ρ := by
    refine hg.localGal_le _ ?_ ?_ ?_
    · exact (hZ.isCompact.image (continuous_residueAction p)).isClosed.preimage
        (continuous_residueAction p)
    · rw [Subgroup.comap_map_eq]
      simp only [ρ, ker_residueAction]
      exact inf_le_left.trans le_sup_right
    · rw [Subgroup.comap_map_eq]
      exact (show Z ≤ Z ⊔ ρ.ker from le_sup_left)
        ((Subgroup.le_topologicalClosure _) (Subgroup.mem_zpowers g))
  obtain ⟨y, hy, he⟩ := le hx
  have leZ : Z ≤ localGal K ι := Subgroup.topologicalClosure_minimal _
    (Subgroup.zpowers_le.mpr hg.1) (isClosed_localGal K ι)
  refine ⟨y, ?_, y⁻¹ * x, (mem_localInertia K ι).mpr ⟨?_, mul_mem (inv_mem (leZ hy)) hx⟩, by simp⟩
  · rw [← closure_range_zpow_eq_pow, ← Subgroup.coe_zpowers, ← Subgroup.topologicalClosure_coe]
    exact hy
  · rw [← ker_residueAction, MonoidHom.mem_ker, map_mul, map_inv, he, inv_mul_cancel]

theorem IsGeoFrobAt.mem_closure [NumberField K] {g x : GQp p}
    (hg : IsGeoFrobAt K ι g) (hx : x ∈ localGal K ι) :
    x ∈ closure {h | ∃ n : ℕ, ∃ i ∈ localInertia K ι, g ^ n * i = h} := by
  obtain ⟨_, hy, i, hi, rfl⟩ := hg.factor hx
  refine Set.MapsTo.closure (f := (· * i)) ?_ (by fun_prop) hy
  rintro _ ⟨n, rfl⟩; exact ⟨n, i, hi, rfl⟩

theorem unram_factor_dense {g : GQp p} (hg : IsGeoFrob g p) :
    Dense {h | ∃ n : ℕ, ∃ i ∈ inertia p, g ^ n * i = h} := by
  intro x
  let ι : qbar →+* Qpbar p := Classical.arbitrary _
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [localInertia, localGal_bot, inf_top_eq] using
    this.mem_closure (x := x) (by simp)

theorem dense_localGal {g : localGal K ι} [NumberField K]
    (hg : IsGeoFrob (g : GQp p) (resCard K ι)) :
    Dense {h : localGal K ι | ∃ n : ℕ, ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ g ^ n * i = h} := by
  intro x
  rw [closure_subtype]
  have hg' : IsGeoFrobAt K ι g := ⟨g.prop, hg⟩
  refine closure_mono ?_ (hg'.mem_closure x.prop)
  rintro _ ⟨n, i, hi, rfl⟩
  exact ⟨_, ⟨n, ⟨i, hi.2⟩, hi.1, rfl⟩, rfl⟩

theorem IsGeoFrobK.range_le [NumberField K] {σ : GK K}
    (hσ : IsGeoFrobK K ι σ)
    (H : Subgroup (GK K)) (hH : IsClosed (H : Set (GK K)))
    (hi : ∀ i : localGal K ι, (i : GQp p) ∈ inertia p → resK K ι i ∈ H) (h : σ ∈ H) :
    (resK K ι).range ≤ H := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rintro _ ⟨x, rfl⟩
  refine closure_minimal ?_ (hH.preimage (continuous_resK K ι)) (dense_localGal hg x)
  rintro _ ⟨n, i, hi', rfl⟩
  change resK K ι (_ * _) ∈ H
  rw [map_mul, map_pow]
  exact H.mul_mem (H.pow_mem h _) (hi i hi')

/-! ### Changing Frobenius at a fixed place -/

theorem IsGeoFrobAt.iff {g h : GQp p} (hg : IsGeoFrobAt K ι g) :
    IsGeoFrobAt K ι h ↔ g⁻¹ * h ∈ localInertia K ι := by
  rw [mem_localInertia]
  constructor
  · intro hh
    exact ⟨hg.2.inv_mul_mem_inertia hh.2, mul_mem (inv_mem hg.1) hh.1⟩
  · rintro ⟨hi, hh⟩
    rw [← mul_inv_cancel_left g h]
    exact ⟨mul_mem hg.1 hh, hg.2.mul_inertia hi⟩

theorem IsGeoFrobK.iff {σ τ : GK K} (hσ : IsGeoFrobK K ι σ) :
    IsGeoFrobK K ι τ ↔
      ∃ i : localGal K ι, (i : GQp p) ∈ inertia p ∧ σ * resK K ι i = τ := by
  obtain ⟨g, hg, rfl⟩ := (isGeoFrobK_iff ..).mp hσ
  rw [isGeoFrobK_iff]
  constructor
  · rintro ⟨h, hh, rfl⟩
    exact ⟨g⁻¹ * h, hg.inv_mul_mem_inertia hh, by rw [← map_mul, mul_inv_cancel_left]⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨g * i, hg.mul_inertia hi, map_mul ..⟩

variable {ι' : qbar →+* Qpbar p}

theorem samePlace_qbar_iff_post :
    SamePlace qbar ι ι' ↔ ∃ g : GQp p, g.toRingHom.comp ι = ι' := by
  constructor
  · intro h
    obtain ⟨g, hg⟩ := h.exists_post_eq
    exact ⟨g, RingHom.ext fun x => hg x x.prop⟩
  · rintro ⟨g, rfl⟩; exact samePlace_post qbar ι g

theorem isGeoFrobK_iff_of_samePlace (h : SamePlace qbar ι ι') (σ : GK K) :
    IsGeoFrobK K ι σ ↔ IsGeoFrobK K ι' σ := by
  obtain ⟨_, rfl⟩ := samePlace_qbar_iff_post.mp h
  exact (isGeoFrobK_post ..).symm

/-! ### Base change -/

theorem IsGeoFrob.dvd [Finite (res F)] {n : ℕ} {g : GQp p}
    (hg : IsGeoFrob g (p ^ n)) (h : g ∈ F.fixingSubgroup) :
    Module.finrank (res ℚ_[p]) (res F) ∣ n := by
  let := Fintype.ofFinite (res ℚ_[p])
  rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic,
    orderOf_dvd_iff_pow_eq_one]
  refine AlgEquiv.ext fun x => ?_
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
    ← Nat.card_eq_fintype_card, card_res_qp]
  apply (algebraMap (res F) (res (Qpbar p))).injective
  rw [map_pow]
  have hx := smul_res_algebraMap p g
    (fun z : F => (F.mem_fixingSubgroup_iff g).mp h z z.prop) x
  simpa only [AlgEquiv.one_apply, hx] using hg.res_eq (algebraMap (res F) (res (Qpbar p)) x)

section BaseChange

variable {L : IntermediateField ℚ ℂ} [NumberField K] [NumberField L]
  {g : GQp p} {σ : GK K}

theorem IsGeoFrob.resDeg_dvd {n : ℕ} (hg : IsGeoFrob g (p ^ n))
    (h : g ∈ localGal K ι) :
    resDeg K ι ∣ n := by
  rw [resDeg_eq_finrank]; exact hg.dvd _ (by simpa)

theorem IsGeoFrobAt.resDeg_eq (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    resDeg L ι = resDeg K ι :=
  Nat.dvd_antisymm
    (IsGeoFrob.resDeg_dvd (by rw [← resCard_eq_pow]; exact hg.2) hL)
    (resDeg_dvd ι h)

theorem IsGeoFrobAt.baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hL : g ∈ localGal L ι) :
    IsGeoFrobAt L ι g :=
  ⟨hL, by rw [resCard_eq_pow, hg.resDeg_eq h hL, ← resCard_eq_pow]; exact hg.2⟩

theorem IsGeoFrobK.resDeg_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resDeg L ι = resDeg K ι := by
  obtain ⟨g, hg, he⟩ := hσ
  exact hg.resDeg_eq h (by rw [mem_localGal, he]; exact hL)

theorem IsGeoFrobK.resCard_eq (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    resCard L ι = resCard K ι := by
  rw [resCard_eq_pow, hσ.resDeg_eq h hL, ← resCard_eq_pow]

theorem IsGeoFrobK.baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hL : (σ : GQ) ∈ GK L) :
    IsGeoFrobK L ι ⟨σ, hL⟩ := by
  obtain ⟨g, hg, he⟩ := hσ
  exact ⟨g, hg.baseChange h (by rw [mem_localGal, he]; exact hL), he⟩

theorem IsGeoFrobAt.pow_baseChange (hg : IsGeoFrobAt K ι g)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    IsGeoFrobAt L ι (g ^ (resDeg L ι / resDeg K ι)) := by
  have he : IsGeoFrob (g ^ (resDeg L ι / resDeg K ι)) (resCard L ι) := by
    rw [resCard_eq_pow_div ι h]
    exact hg.2.pow _
  obtain ⟨f, hf⟩ := exists_geoFrobAt L ι
  refine hf.iff.mpr ?_
  rw [mem_localInertia]
  have hi := hf.2.inv_mul_mem_inertia he
  exact ⟨hi, hu ((mem_localInertia ..).mpr ⟨hi, mul_mem
    (inv_mem (localGal_antitone ι h hf.1)) (pow_mem hg.1 _)⟩)⟩

theorem IsGeoFrobK.pow_baseChange (hσ : IsGeoFrobK K ι σ)
    (h : K ≤ L) (hu : localInertia K ι ≤ localGal L ι) :
    ∃ τ, IsGeoFrobK L ι τ ∧
      (τ : GQ) = (σ : GQ) ^ (resDeg L ι / resDeg K ι) := by
  obtain ⟨g, hg, he⟩ := hσ
  have hg' := hg.pow_baseChange h hu
  exact ⟨⟨_, (mem_localGal ..).mp hg'.1⟩, ⟨_, hg', rfl⟩,
    by change resQ ι _ = _; rw [map_pow, he]⟩

theorem IsGeoFrob.pow_resDeg (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) :
    IsGeoFrobAt K ι (g ^ resDeg K ι) := by
  have : IsGeoFrobAt ⊥ ι g := by simpa
  simpa only [resDeg_bot, Nat.div_one] using this.pow_baseChange bot_le (inf_le_left.trans hu)

theorem IsGeoFrob.pow_mem_iff (hg : IsGeoFrob g p)
    (hu : inertia p ≤ localGal K ι) (n : ℕ) :
    g ^ n ∈ localGal K ι ↔ resDeg K ι ∣ n := by
  refine ⟨(hg.pow n).resDeg_dvd, ?_⟩
  rintro ⟨_, rfl⟩
  rw [pow_mul]
  exact pow_mem (hg.pow_resDeg hu).1 _

end BaseChange

/-! ### Inertia index -/

theorem relIndex_sup {G : Type*} [Group G] (H N : Subgroup G) [N.Normal] :
    H.relIndex N = H.relIndex (H ⊔ N) := by
  rw [sup_comm]
  let f := Subgroup.quotientSubgroupOfEmbeddingOfLE H (show N ≤ N ⊔ H from le_sup_left)
  refine Nat.card_eq_of_bijective f ⟨f.injective, ?_⟩
  rintro ⟨⟨x, hx⟩⟩
  obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup_of_normal_left.mp hx
  refine ⟨QuotientGroup.mk (⟨y, hy⟩ : N), ?_⟩
  apply QuotientGroup.eq.mpr
  change y⁻¹ * (y * z) ∈ H
  simpa using hz

theorem relIndex_inertia_mul_finrank :
    F.fixingSubgroup.relIndex (inertia p) * Module.finrank (res ℚ_[p]) (res F) =
      Module.finrank ℚ_[p] F := by
  rw [relIndex_sup, ← index_fixingSubgroup_sup_inertia,
    Subgroup.relIndex_mul_index le_sup_left, finrank_eq_fixingSubgroup_index]

section
variable (K) [NumberField K] (ι)

theorem relIndex_localGal_inertia :
    (localGal K ι).relIndex (inertia p) = (finPlace K ι).e := by
  refine Nat.eq_of_mul_eq_mul_right (resDeg_pos K ι) ?_
  rw [← finrank_localField_eq, ← fixingSubgroup_localField,
    resDeg_eq_finrank, relIndex_inertia_mul_finrank]

theorem relIndex_localInertia :
    (localInertia K ι).relIndex (inertia p) = (finPlace K ι).e := by
  rw [localInertia, Subgroup.inf_relIndex_left, relIndex_localGal_inertia]

theorem inertia_le_localGal_iff :
    inertia p ≤ localGal K ι ↔ (finPlace K ι).e = 1 := by
  rw [← relIndex_localGal_inertia, Subgroup.relIndex_eq_one]

theorem index_localGal_sup_inertia :
    (localGal K ι ⊔ inertia p).index = resDeg K ι := by
  rw [← fixingSubgroup_localField, index_fixingSubgroup_sup_inertia, resDeg_eq_finrank]

variable {K} {L : IntermediateField ℚ ℂ} [NumberField L]

theorem relIndex_localInertia_of_le (h : K ≤ L) :
    (localInertia L ι).relIndex (localInertia K ι) * (finPlace K ι).e = (finPlace L ι).e := by
  rw [← relIndex_localInertia, Subgroup.relIndex_mul_relIndex _ _ _ (localInertia_antitone ι h)
    inf_le_left, relIndex_localInertia]

theorem localInertia_le_localGal_iff (h : K ≤ L) :
    localInertia K ι ≤ localGal L ι ↔ (finPlace L ι).e = (finPlace K ι).e := by
  rw [← relIndex_localInertia_of_le ι h, mul_eq_right₀ (finPlace K ι).e_pos.ne',
    Subgroup.relIndex_eq_one]
  exact ⟨fun h => le_inf inf_le_left h, fun h => h.trans inf_le_right⟩

end

/-! ### Good primes -/

open NumberField

variable (p K) [NumberField K]

theorem not_dvd_discr_iff :
    ¬(p : ℤ) ∣ discr K ↔ ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  have hp := (Fact.out : p.Prime)
  rw [not_dvd_discr_iff_isUnramifiedIn K (𝓞 K) (Nat.prime_iff_prime_int.mp hp),
    Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  simp only [inertia_le_localGal_iff]
  constructor
  · intro h ι
    apply h
    exact ⟨by rw [FinPlace.under_int, resPrime_finPlace]⟩
  · intro h P hP hlo
    have pne : Ideal.span {(p : ℤ)} ≠ ⊥ := by
      simp [hp.ne_zero]
    let v : FinPlace K := ⟨P, hP, Ideal.ne_bot_of_liesOver_of_ne_bot pne P⟩
    have hv : v.resPrime.val = p := by
      change Ideal.absNorm (P.under ℤ) = p
      rw [← hlo.over, Ideal.absNorm_span_natCast]
      simp
    obtain ⟨ι, hi⟩ := pPlace_surjective K p ⟨v, hv⟩
    have he : finPlace K ι = v := congrArg Subtype.val hi
    change v.e = 1
    rw [← he, h]

theorem eventually_inertia_le :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, inertia p ≤ localGal K ι := by
  rw [eventually_cofinite]
  have h := (Set.finite_Iic (discr K).natAbs).preimage
    (f := fun p : Nat.Primes => p.val) (Subtype.val_injective.injOn)
  refine h.subset fun p hp => Nat.le_of_dvd (Int.natAbs_pos.mpr (discr_ne_zero _)) ?_
  rw [← Int.natCast_dvd]
  exact not_not.mp (mt (not_dvd_discr_iff p K).mp hp)

theorem eventually_localInertia_eq :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ ι : qbar →+* Qpbar p, localInertia K ι = inertia p :=
  (eventually_inertia_le K).mono fun _ h ι => inf_eq_left.mpr (h ι)

theorem eventually_resQ_mem {s : Set GQ} (hs : s ∈ 𝓝 (1 : GQ)) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p), ∀ g ∈ inertia p, resQ ι g ∈ s := by
  obtain ⟨L, hL, _, _, h⟩ := exists_galois_GK_subset ⊥ hs
  exact (eventually_inertia_le L).mono fun _ hu ι _ hg => h (hu ι hg)

omit [NumberField K] in
theorem eventually_resK_mem {s : Set (GK K)} (hs : s ∈ 𝓝 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* Qpbar p) (g : localGal K ι),
      (g : GQp p) ∈ inertia p → resK K ι g ∈ s := by
  rw [nhds_subtype] at hs
  obtain ⟨t, ht, h⟩ := hs
  exact (eventually_resQ_mem ht).mono fun _ hu ι _ hg => h (hu ι _ hg)

end OAI.NumberTheory.Transcendence.Arith.Local
