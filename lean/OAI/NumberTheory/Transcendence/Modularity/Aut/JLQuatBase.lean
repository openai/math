module

public import Mathlib.GroupTheory.Index
public import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
public import Mathlib.NumberTheory.Padics.ProperSpace
public import Mathlib.Algebra.QuaternionBasis
public import Mathlib.Topology.Algebra.Module.ModuleTopology
public import Mathlib.Topology.Algebra.Monoid
public import OAI.NumberTheory.Transcendence.Modularity.Base
public import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.GroupTheory.PGroup

/-!
# Quaternion algebras and the local division quaternion group

Part of the definite Jacquet–Langlands comparison for Modularity.
* `QA`: foundational operations on quaternion algebras ℍ[K,a,b].
* `Dq q`: multiplicative group of a standard nonsplit quaternion
  algebra `Dq.Alg q` over ℚ_q. Here q : Nat.Primes.
* Its reduced norm `Dq.nrd q`, maximal compact `Dq.U q`,
  standard uniformizer `Dq.uniformizer q` of reduced norm q
  and countable basis of normal pro-q open subgroups
  `Dq.filtration q`.
-/

namespace OAI.NumberTheory.Transcendence.Modularity

open scoped Quaternion
open QuaternionAlgebra
open Topology

noncomputable section

@[expose] public section

namespace QA

variable {K : Type*} [CommRing K] {a b : K}

local notation "D" => ℍ[K,a,b]

/-- Reduced norm. -/
def nrd : D →*₀ K where
  toFun x := (x * star x).re
  map_one' := by simp
  map_zero' := by simp
  map_mul' x y := by
    change (x*y * star (x*y)).re = _
    apply algebraMap_injective (c₁ := a) (c₂ := 0) (c₃ := b)
    rw [map_mul, coe_algebraMap, ← mul_star_eq_coe, ← mul_star_eq_coe x, star_mul,
      ← mul_assoc, mul_assoc x, mul_star_eq_coe y, mul_assoc, coe_commutes, ← mul_assoc]
    rfl

theorem nrd_def (x : D) :
    nrd x = x.re^2 - a * x.imI^2 - b * (x.imJ^2 - a * x.imK^2) := by
  change (x * star x).re = _
  simp; ring

/-- Reduced trace. -/
def trd : D →ₗ[K] K := (2:K) • reₗ a 0 b

theorem trd_def (x : D) : trd x = 2 * x.re := rfl

theorem mul_star (x : D) : x * star x = algebraMap K D (nrd x) :=
  x.mul_star_eq_coe

theorem star_mul_self (x : D) : star x * x = algebraMap K D (nrd x) := by
  rw [← mul_star]
  exact star_comm_self.eq

theorem add_star (x : D) : x + star x = algebraMap K D (trd x) := by
  rw [self_add_star', zero_mul, add_zero]
  rfl

theorem char (x : D) :
    x ^ 2 - trd x • x + algebraMap K D (nrd x) = 0 := by
  rw [sq, Algebra.smul_def, ← add_star, add_mul, star_mul_self]
  abel

@[simp] theorem nrd_algebraMap (r : K) :
    nrd (algebraMap K D r) = r ^ 2 := by simp [nrd_def, algebraMap_eq]

@[simp] theorem trd_algebraMap (r : K) :
    trd (algebraMap K D r) = 2 * r := rfl

theorem nrd_smul (r : K) (x : D) :
    nrd (r • x) = r ^ 2 * nrd x := by rw [Algebra.smul_def, map_mul, nrd_algebraMap]

theorem isUnit_iff (x : D) : IsUnit x ↔ IsUnit (nrd x) := by
  refine ⟨(·.map nrd), fun h => ?_⟩
  have : IsUnit (star x * x) := (star_mul_self x).symm ▸ h.map _
  exact (star_comm_self.isUnit_mul_iff.mp this).2

end QA

section Topology

variable {K : Type*} [CommRing K] {a b : K} [TopologicalSpace K]
local notation "D" => ℍ[K,a,b]

scoped instance qaTopology : TopologicalSpace D := moduleTopology K D

scoped instance qaModuleTopology : IsModuleTopology K D := ⟨rfl⟩

variable [IsTopologicalRing K]

scoped instance qaTopRing : IsTopologicalRing D :=
  IsModuleTopology.isTopologicalRing K D

def QA.tupleHomeo (a b : K) : ℍ[K,a,b] ≃ₜ (Fin 4 → K) where
  __ := linearEquivTuple a 0 b
  continuous_toFun :=
    IsModuleTopology.continuous_of_linearMap (linearEquivTuple _ _ _).toLinearMap
  continuous_invFun :=
    IsModuleTopology.continuous_of_linearMap (linearEquivTuple _ _ _).symm.toLinearMap

scoped instance qaT2 [T2Space K] : T2Space D := (QA.tupleHomeo a b).symm.t2Space

scoped instance qaLocallyCompact [LocallyCompactSpace K] : LocallyCompactSpace D :=
  (QA.tupleHomeo a b).isOpenEmbedding.locallyCompactSpace

scoped instance qaTD [TotallyDisconnectedSpace K] : TotallyDisconnectedSpace D :=
  (QA.tupleHomeo a b).symm.totallyDisconnectedSpace

namespace QA

theorem continuous_trd : Continuous (trd : D → K) :=
  IsModuleTopology.continuous_of_linearMap _

theorem continuous_star : Continuous (star : D → D) := by
  have : (star : D → D) = fun x => algebraMap K D (trd x) - x := funext fun x => by
    rw [← add_star]; abel
  rw [this]
  exact ((continuous_algebraMap K D).comp continuous_trd).sub continuous_id

theorem continuous_nrd : Continuous (nrd : D → K) :=
  (IsModuleTopology.continuous_of_linearMap (reₗ a 0 b)).comp
    (continuous_id.mul continuous_star)

end QA

end Topology

end

/-! ## A standard nonsplit quaternion over each ℚ_q

To minimize imports, we directly choose a symbol algebra nonsplit modulo
the valuation. The first generator adjoins an unramified quadratic
extension; the second squares to minus a uniformizer.
-/

namespace Dq

variable (q : Nat.Primes)

private theorem exists_param :
    ∃ c : ℚ_[q], ‖c‖ ≤ 1 ∧ ∀ t : ℚ_[q], ‖t^2 + t + c‖ = max ‖t‖ 1 ^ 2 := by
  have : ¬ Function.Surjective (fun t : ZMod q => t^2 + t) := by
    rw [← Finite.injective_iff_surjective]
    exact fun hi => (neg_ne_zero.mpr one_ne_zero) (hi (by simp))
  unfold Function.Surjective at this
  push Not at this
  obtain ⟨u, hu⟩ := this
  let c : ℤ_[q] := - (u.val : ℤ_[q])
  refine ⟨c, c.property, fun t => ?_⟩
  rcases le_or_gt ‖t‖ 1 with h | h
  · let x : ℤ_[q] := ⟨t,h⟩
    have hx : ‖x^2 + x + c‖ = 1 := by
      rw [← PadicInt.isUnit_iff, ← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod]
      simpa [RingHom.mem_ker, c, ← sub_eq_add_neg, sub_eq_zero] using hu (PadicInt.toZMod x)
    rw [max_eq_right h, one_pow]
    replace hx : ‖((x^2+x+c : ℤ_[q]) : ℚ_[q])‖ = 1 := hx
    rwa [PadicInt.coe_add, PadicInt.coe_add, PadicInt.coe_pow] at hx
  rw [add_assoc, max_eq_left h.le]

  have ht : ‖t + (c : ℚ_[q])‖ < ‖t^2‖ := by
    rw [norm_pow]
    refine lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max _ _) ?_
    rw [max_eq_left (c.property.trans h.le)]
    nlinarith
  rw [Padic.add_eq_max_of_ne ht.ne', max_eq_left ht.le, norm_pow]

private theorem exists_d :
    ∃ d : ℚ_[q], ∀ x y : ℚ_[q], ‖x^2 - d*y^2‖ = max ‖x-y‖ ‖2*y‖ ^ 2 := by
  obtain ⟨c, _, hc⟩ := exists_param q
  refine ⟨1 - 4*c, fun x y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  let t := (x-y)/(2*y)
  have : x^2 - (1-4*c)*y^2 = (t^2+t+c)*(2*y)^2 := by
    dsimp [t]; field_simp; ring
  rw [this, norm_mul, norm_pow, hc, ← mul_pow, max_mul_of_nonneg _ _ (norm_nonneg _),
    ← norm_mul, div_mul_cancel₀ _ (mul_ne_zero two_ne_zero hy), one_mul]

public def d : ℚ_[q] := (exists_d q).choose

public theorem d_spec (x y : ℚ_[q]) : ‖x^2 - d q*y^2‖ = max ‖x-y‖ ‖2*y‖ ^ 2 :=
  (exists_d q).choose_spec x y

public theorem d_ne_zero : d q ≠ 0 := by
  intro h
  have := d_spec q 0 1
  simp [h] at this
  exact (by positivity : max 1 ‖(2:ℚ_[q])‖ ^ 2 ≠ 0) this.symm

private theorem orthogonal (x y : ℚ_[q]) (hx : x ≠ 0) :
    ‖x‖^2 ≠ ‖(q : ℚ_[q])‖ * ‖y‖^2 := by
  by_cases hy : y = 0
  · simp [hy,hx]
  have hq : (1:ℝ) < q := by exact_mod_cast q.2.one_lt
  rw [Padic.norm_p, Padic.norm_eq_zpow_neg_valuation hx, Padic.norm_eq_zpow_neg_valuation hy,
    sq, sq, ← zpow_add₀ (by linarith), ← zpow_add₀ (by linarith), ← zpow_neg_one,
    ← zpow_add₀ (by linarith)]
  intro h
  have := (zpow_right_strictMono₀ hq).injective h
  omega

end Dq

@[expose] public section

variable (q : Nat.Primes)

abbrev Dq.Alg := ℍ[ℚ_[q], Dq.d q, - (q : ℚ_[q])]

/-- Standard local nonsplit quaternion multiplicative group. -/
abbrev Dq := (Dq.Alg q)ˣ

namespace Dq

instance : IsTopologicalGroup (Dq q) :=
  inferInstanceAs (IsTopologicalGroup (Dq.Alg q)ˣ)

theorem norm_nrd (x : Alg q) :
    ‖QA.nrd x‖ =
      max (max ‖x.re - x.imI‖ ‖2*x.imI‖ ^ 2)
        (‖(q : ℚ_[q])‖ * max ‖x.imJ - x.imK‖ ‖2*x.imK‖ ^ 2) := by
  rw [QA.nrd_def, neg_mul, sub_neg_eq_add, ← d_spec, ← d_spec, ← norm_mul]
  by_cases hx : x.re ^ 2 - d q * x.imI ^ 2 = 0
  · simp [hx]; positivity
  apply Padic.add_eq_max_of_ne
  rw [norm_mul, d_spec, d_spec]
  have aux (u v : ℚ_[q]) : ∃ z, max ‖u‖ ‖v‖ = ‖(z : ℚ_[q])‖ :=
    (max_choice _ _).elim (fun h => ⟨u,h⟩) (fun h => ⟨v,h⟩)
  obtain ⟨s,hs⟩ := aux (x.re - x.imI) (2*x.imI)
  obtain ⟨t,ht⟩ := aux (x.imJ - x.imK) (2*x.imK)
  rw [hs, ht]
  apply orthogonal
  intro h
  have := norm_ne_zero_iff.mpr hx
  rw [d_spec, hs, h] at this
  simp at this

theorem nrd_eq_zero (x : Alg q) : QA.nrd x = 0 ↔ x = 0 := by
  refine ⟨fun hx => ?_, fun h => by rw [h,map_zero]⟩
  have hq : (0:ℝ) < ‖(q:ℚ_[q])‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.2.ne_zero)
  have := (norm_nrd q x).ge

  rw [hx, norm_zero, max_le_iff] at this
  have h := (sq_eq_zero_iff.mp (this.1.antisymm (sq_nonneg _))).le
  have k := (sq_eq_zero_iff.mp ((nonpos_of_mul_nonpos_right this.2 hq).antisymm (sq_nonneg _))).le
  simp only [max_le_iff, norm_le_zero_iff, mul_eq_zero, sub_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at h k
  exact QuaternionAlgebra.ext (h.1.trans h.2) h.2 (k.1.trans k.2) k.2

theorem isUnit_iff (x : Alg q) : IsUnit x ↔ x ≠ 0 := by
  rw [QA.isUnit_iff, isUnit_iff_ne_zero, ne_eq, nrd_eq_zero]

def nrd : Dq q →* ℚ_[q]ˣ := Units.map QA.nrd.toMonoidHom

def scalar : ℚ_[q]ˣ →* Dq q := Units.map (algebraMap ℚ_[q] (Alg q)).toMonoidHom

@[simp] theorem nrd_scalar (x : ℚ_[q]ˣ) : nrd q (scalar q x) = x^2 :=
  Units.ext (QA.nrd_algebraMap x.val)

theorem commute_scalar (x : ℚ_[q]ˣ) (y : Dq q) : Commute (scalar q x) y :=
  Units.ext (Algebra.commutes x.val y.val)

@[fun_prop] theorem continuous_nrd : Continuous (nrd q) :=
  Units.continuous_map QA.continuous_nrd

@[fun_prop] theorem continuous_scalar : Continuous (scalar q) :=
  Units.continuous_map (continuous_algebraMap ..)

/-- A uniformizer of reduced norm q. -/
def uniformizer : Dq q := ((isUnit_iff q ⟨0,0,1,0⟩).mpr
  (fun h => one_ne_zero <| congrArg imJ h)).unit

@[simp] theorem nrd_uniformizer : (nrd q (uniformizer q) : ℚ_[q]) = q := by
  change QA.nrd (⟨0,0,1,0⟩ : Alg q) = _
  simp [QA.nrd_def]

/-- Reduced norm valuation. -/
def ord (x : Dq q) : ℤ := (nrd q x : ℚ_[q]).valuation

@[simp] theorem ord_one : ord q 1 = 0 := by simp [ord]
theorem ord_mul (x y : Dq q) : ord q (x*y) = ord q x + ord q y := by
  simp [ord, Padic.valuation_mul]
@[simp] theorem ord_uniformizer : ord q (uniformizer q) = 1 := by simp [ord]

def ordHom : Dq q →* Multiplicative ℤ where
  toFun x := .ofAdd (ord q x)
  map_mul' := ord_mul q
  map_one' := ord_one q

theorem ord_inv (x : Dq q) : ord q x⁻¹ = -ord q x := map_inv (ordHom q) x

def U : Subgroup (Dq q) := (ordHom q).ker

theorem mem_U {x : Dq q} : x ∈ U q ↔ ord q x = 0 := Iff.rfl

instance : (U q).Normal := MonoidHom.normal_ker _

theorem norm_nrd_eq (x : Dq q) : ‖(nrd q x : ℚ_[q])‖ = (q:ℝ) ^ (-(ord q x)) :=
  Padic.norm_eq_zpow_neg_valuation (nrd q x).ne_zero

theorem mem_U_iff_norm {x : Dq q} :
    x ∈ U q ↔ ‖(nrd q x : ℚ_[q])‖ = 1 := by
  have hq : (1:ℝ) < q := by exact_mod_cast q.2.one_lt
  rw [norm_nrd_eq, ← zpow_zero (q:ℝ), (zpow_right_strictMono₀ hq).injective.eq_iff,
    neg_eq_zero, mem_U]

end Dq

namespace QA

variable {K : Type*} [Field K] [TopologicalSpace K] [IsTopologicalDivisionRing K] {a b : K}

/-- As usual, quaternion units have the open subset topology. -/
theorem openEmbedding_val [T1Space K] :
    IsOpenEmbedding (Units.val : ℍ[K,a,b]ˣ → _) := by
  let X := {x : ℍ[K,a,b] | nrd x ≠ 0}
  have hu (x : ℍ[K,a,b]) : IsUnit x ↔ x ∈ X := (isUnit_iff x).trans isUnit_iff_ne_zero
  let u (x : X) := ((hu x).mpr x.property).unit
  have hc : Continuous u := by
    rw [Units.continuous_iff]
    refine ⟨continuous_subtype_val, ?_⟩
    have : (fun x => (↑((u x)⁻¹) : ℍ[K,a,b])) =
        fun x => (nrd x.val)⁻¹ • star x.val := funext fun x => by
      apply (u x).isUnit.mul_right_inj.mp
      rw [Units.mul_inv, mul_smul_comm]
      change 1 = _ • (x.val * star x.val)
      rw [mul_star, Algebra.smul_def, ← map_mul, inv_mul_cancel₀ x.property, map_one]
    rw [this]
    exact ((continuous_nrd.comp continuous_subtype_val).inv₀ (fun x => x.property)).smul
      (continuous_star.comp continuous_subtype_val)
  let e : ℍ[K,a,b]ˣ ≃ₜ X :=
    { toFun x := ⟨x,(hu _).mp x.isUnit⟩
      invFun := u
      left_inv _ := Units.ext rfl
      right_inv _ := rfl
      continuous_toFun := Units.continuous_val.subtype_mk _
      continuous_invFun := hc }
  have : IsOpen X := isOpen_ne_fun continuous_nrd continuous_const
  exact this.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding

end QA

scoped instance : TotallyDisconnectedSpace (Dq q) :=
  QA.openEmbedding_val.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

namespace QA

variable {K : Type*} [NormedField K] [ProperSpace K] {a b : K}

/-- Compactness of the reduced norm unit ball in a quaternion division
algebra over a local field. -/
theorem compact_ball (h : ∀ x : ℍ[K,a,b], nrd x = 0 ↔ x = 0) (r : ℝ) :
    IsCompact {x : ℍ[K,a,b] | ‖nrd x‖ ≤ r} := by
  let e := tupleHomeo a b
  let L := linearEquivTuple a 0 b
  let S := e ⁻¹' Metric.sphere 0 1
  have hc : IsCompact S := e.isCompact_preimage.mpr (isCompact_sphere _ _)
  obtain ⟨δ,hδ,hpos⟩ := hc.exists_forall_le' continuous_nrd.norm.continuousOn (a := 0)
    (by
      intro x hx
      rw [norm_pos_iff, ne_eq, h]
      rintro rfl
      simpa using (show L 0 ∈ Metric.sphere 0 1 from hx))
  let B := e ⁻¹' Metric.closedBall 0 (Real.sqrt (r / δ))
  have hb : IsCompact B := e.isCompact_preimage.mpr (isCompact_closedBall _ _)
  refine hb.of_isClosed_subset (isClosed_le continuous_nrd.norm continuous_const) ?_
  intro x hx
  apply mem_closedBall_zero_iff.mpr
  change ‖L x‖ ≤ _
  by_cases hzero : x = 0
  · rw [hzero, map_zero, norm_zero]; positivity
  have hnorm : 0 < ‖L x‖ := norm_pos_iff.mpr ((map_ne_zero_iff _ L.injective).mpr hzero)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup _ Finset.univ_nonempty (fun j => ‖L x j‖₊)

  have hm : ‖L x‖ = ‖L x i‖ := by rw [Pi.norm_def, hi]; rfl
  have hz : (L x i)⁻¹ • x ∈ S := by
    change L _ ∈ Metric.sphere 0 1
    rw [map_smul, mem_sphere_zero_iff_norm, norm_smul, norm_inv, ← hm, inv_mul_cancel₀ hnorm.ne']
  have hp := hpos _ hz
  rw [nrd_smul, norm_mul, norm_pow, norm_inv, ← hm, inv_pow,
    le_inv_mul_iff₀ (pow_pos hnorm 2)] at hp
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hδ).mpr (hp.trans hx))

end QA

namespace Dq

theorem compact_U : IsCompact (U q : Set (Dq q)) := by
  rw [QA.openEmbedding_val.isEmbedding.isCompact_iff]
  have h : Units.val '' (U q : Set (Dq q)) = {x : Alg q | ‖QA.nrd x‖ = 1} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (mem_U_iff_norm q).mp hy
    · intro hx
      have hu : IsUnit x := by
        rw [QA.isUnit_iff, isUnit_iff_ne_zero, ← norm_ne_zero_iff, show ‖QA.nrd x‖ = 1 from hx]
        simp
      exact ⟨hu.unit, (mem_U_iff_norm q).mpr hx, rfl⟩
  rw [h]
  exact (QA.compact_ball (nrd_eq_zero q) 1).of_isClosed_subset
    (isClosed_eq QA.continuous_nrd.norm continuous_const) (fun _ hx => le_of_eq hx)

theorem open_U : IsOpen (U q : Set (Dq q)) := by
  have h : (U q : Set (Dq q)) =
      (fun x => (nrd q x : ℚ_[q])) ⁻¹' Metric.sphere 0 1 := by
    ext x
    rw [Set.mem_preimage, mem_sphere_zero_iff_norm]
    exact mem_U_iff_norm q
  rw [h]
  exact (IsUltrametricDist.isOpen_sphere _ one_ne_zero).preimage
    (Units.continuous_val.comp (continuous_nrd q))

@[fun_prop] theorem continuous_ord : Continuous (ord q) := by
  change Continuous (ordHom q)
  apply continuous_of_continuousAt_one
  intro s hs
  rw [Filter.mem_map]
  filter_upwards [(open_U q).mem_nhds ((U q).one_mem)] with x hx
  have : ordHom q x = ordHom q 1 := by rw [map_one]; exact hx
  exact Set.mem_preimage.mpr (this.symm ▸ mem_of_mem_nhds hs)

theorem norm_nrd_add (x y : Alg q) :
    ‖QA.nrd (x+y)‖ ≤ max ‖QA.nrd x‖ ‖QA.nrd y‖ := by
  rw [norm_nrd, norm_nrd, norm_nrd, max_max_max_comm]
  simp only [re_add, imI_add, imJ_add, imK_add, add_sub_add_comm, mul_add]

  have aux (a b c d : ℚ_[q]) :
      max ‖a+c‖ ‖b+d‖ ^ 2 ≤ max (max ‖a‖ ‖b‖ ^ 2) (max ‖c‖ ‖d‖ ^ 2) := by
    have h : max ‖a+c‖ ‖b+d‖ ≤ max (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖) := by
      rw [max_max_max_comm]
      exact max_le_max (IsUltrametricDist.norm_add_le_max ..)
        (IsUltrametricDist.norm_add_le_max ..)
    refine (pow_le_pow_left₀ (by positivity) h 2).trans ?_
    cases max_choice (max ‖a‖ ‖b‖) (max ‖c‖ ‖d‖) <;> simp [*]
  refine max_le_max (aux ..) ?_
  rw [← mul_max_of_nonneg _ _ (norm_nonneg _)]
  exact mul_le_mul_of_nonneg_left (aux ..) (norm_nonneg _)

theorem nrd_neg (x : Alg q) : QA.nrd (-x) = QA.nrd x := by
  rw [← neg_one_smul ℚ_[q] x, QA.nrd_smul]
  simp

private theorem nrd_one_of_U (x : Dq q) (hx : x ∈ U q) :
    ‖QA.nrd x.val‖ = 1 := (mem_U_iff_norm q).mp hx

private theorem qpos : 0 < ‖(q : ℚ_[q])‖ :=
  norm_pos_iff.mpr (Nat.cast_ne_zero.mpr q.2.ne_zero)

/-- A decreasing countable basis of normal compact opens. -/
def filtration (n : ℕ) : Subgroup (Dq q) where
  carrier := {x | x ∈ U q ∧ ‖QA.nrd (x.val - 1)‖ < ‖(q : ℚ_[q])‖ ^ (n+1)}
  one_mem' := ⟨(U q).one_mem, by
    rw [Units.val_one, sub_self, map_zero, norm_zero]
    exact pow_pos (qpos q) _⟩
  mul_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    refine ⟨mul_mem hx hy, ?_⟩
    rw [Units.val_mul,
      show x.val * y.val - 1 = (x.val - 1) * y.val + (y.val - 1) by
        rw [sub_mul, one_mul]; abel]
    exact lt_of_le_of_lt (norm_nrd_add ..) (max_lt (by
      rwa [map_mul, norm_mul, nrd_one_of_U q y hy, mul_one]) hy')
  inv_mem' := by
    rintro x ⟨hx,hx'⟩
    refine ⟨inv_mem hx, ?_⟩

    rwa [show (x⁻¹).val - 1 = - ((x.val - 1) * (x⁻¹).val) by
      rw [sub_mul, Units.mul_inv, one_mul, neg_sub],
      nrd_neg, map_mul, norm_mul, nrd_one_of_U q _ (inv_mem hx), mul_one]

theorem mem_filtration (x : Dq q) (n : ℕ) :
    x ∈ filtration q n ↔ x ∈ U q ∧ ‖QA.nrd (x.val - 1)‖ < ‖(q : ℚ_[q])‖ ^ (n+1) := Iff.rfl

theorem filtration_le (n : ℕ) : filtration q n ≤ U q := fun _ h => h.1

private theorem qlt : ‖(q : ℚ_[q])‖ < 1 := by
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast q.2.one_lt)

theorem filtration_antitone : Antitone (filtration q) :=
  fun _ _ h _ hx => ⟨hx.1, hx.2.trans_le (pow_le_pow_of_le_one (qpos q).le
    (qlt q).le (Nat.add_le_add_right h _))⟩

theorem filtration_open (n : ℕ) : IsOpen (filtration q n : Set (Dq q)) :=
  (open_U q).inter (isOpen_lt
    (QA.continuous_nrd.comp (Units.continuous_val.sub continuous_const)).norm continuous_const)

theorem filtration_compact (n : ℕ) : IsCompact (filtration q n : Set (Dq q)) :=
  (compact_U q).of_isClosed_subset ((filtration q n).isClosed_of_isOpen (filtration_open q n))
    (filtration_le q n)

instance (n : ℕ) : (filtration q n).Normal where
  conj_mem := by
    rintro x ⟨hx,hx'⟩ y
    refine ⟨Subgroup.Normal.conj_mem inferInstance _ hx _, ?_⟩
    rwa [Units.val_mul, Units.val_mul,
      show y.val * x.val * (y⁻¹).val - 1 = y.val * (x.val - 1) * (y⁻¹).val by
        rw [mul_sub, mul_one, sub_mul, Units.mul_inv],
      map_mul, map_mul, mul_right_comm, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem filtration_basis {S : Set (Dq q)} (h : S ∈ 𝓝 1) :
    ∃ n, (filtration q n : Set (Dq q)) ⊆ S := by
  obtain ⟨r,hr,hmin⟩ := ((compact_U q).diff isOpen_interior).exists_forall_le'
    (s := _ \ interior S)
    (f := fun x => ‖QA.nrd (x.val - 1)‖)
    (by
      have hc : Continuous (fun x : Dq q => x.val - 1) :=
        Units.continuous_val.sub continuous_const
      have hf : Continuous (fun x : Dq q => QA.nrd (x.val - 1)) :=
        QA.continuous_nrd.comp hc
      exact hf.norm.continuousOn)
    (a := 0) (by
      intro x hx
      rw [norm_pos_iff, ne_eq, nrd_eq_zero, sub_eq_zero]
      intro hx'
      have : x = 1 := Units.ext hx'
      exact hx.2 (this.symm ▸ mem_interior_iff_mem_nhds.mpr h))
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (qlt q)
  refine ⟨n, fun x hx => interior_subset ?_⟩
  by_contra hxi
  exact (hx.2.trans ((pow_le_pow_of_le_one (qpos q).le (qlt q).le
    (Nat.le_succ n)).trans_lt hn)).not_ge (hmin x ⟨hx.1,hxi⟩)

theorem filtration_pow {n : ℕ} {x : Dq q} (hx : x ∈ filtration q n) :
    x ^ (q : ℕ) ∈ filtration q (n+1) := by
  let dx (y : Dq q) := y.val - 1
  let r := ‖(q : ℚ_[q])‖
  have err (m : ℕ) : ‖QA.nrd (dx (x^m) - (m:ℚ_[q]) • dx x)‖ < r^(n+1+1) := by
    induction m with
    | zero =>
      simpa [dx,r] using pow_pos (qpos q) (n+1+1)
    | succ m ih =>
      have e : dx (x^(m+1)) - ((m+1:ℕ):ℚ_[q]) • dx x =
          (dx (x^m) - (m:ℚ_[q]) • dx x) + dx (x^m) * dx x := by
        unfold dx
        rw [pow_succ, Units.val_mul, Nat.cast_add, add_smul, Nat.cast_one, one_smul,
          sub_mul, mul_sub, mul_one, one_mul]
        abel
      rw [e]
      refine lt_of_le_of_lt (norm_nrd_add ..) (max_lt ih ?_)
      rw [map_mul, norm_mul, pow_succ]
      exact mul_lt_mul'' (pow_mem hx m).2
        (hx.2.trans_le (pow_le_of_le_one (qpos q).le (qlt q).le (by omega)))
        (norm_nonneg _) (norm_nonneg _)

  refine ⟨pow_mem hx.1 _, ?_⟩
  change ‖QA.nrd (dx _)‖ < _
  rw [← sub_add_cancel (dx (x ^ (q:ℕ))) ((q:ℚ_[q]) • dx x)]
  refine lt_of_le_of_lt (norm_nrd_add ..) (max_lt (err q) ?_)
  rw [QA.nrd_smul, norm_mul, norm_pow, pow_succ _ (n+1), mul_comm]
  exact mul_lt_mul'' hx.2 (by rw [sq]; exact mul_lt_of_lt_one_right (qpos q) (qlt q)) (norm_nonneg _) (sq_nonneg _)

theorem filtration_relIndex (m n : ℕ) :
    ∃ k : ℕ, (filtration q n).relIndex (filtration q m) = (q : ℕ) ^ k := by
  let K := (filtration q n).subgroupOf (filtration q m)
  have : CompactSpace (filtration q m) := isCompact_iff_compactSpace.mp (filtration_compact q m)
  have : Finite ((filtration q m) ⧸ K) :=
    K.quotient_finite_of_isOpen ((filtration_open q n).preimage continuous_subtype_val)
  suffices h : IsPGroup (q : ℕ) ((filtration q m) ⧸ K) from h.exists_card_eq
  rintro a
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective K a
  refine ⟨n, ?_⟩
  rw [← map_pow, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
  have h (i : ℕ) : x.val ^ ((q:ℕ)^i) ∈ filtration q i := by
    induction i with
    | zero => simpa using filtration_antitone q (Nat.zero_le _) x.property
    | succ i ih => rw [pow_succ, pow_mul]; exact filtration_pow q ih
  exact h n

/-- The quotient by the center is not discrete. -/
theorem center_not_open : ¬ IsOpen ((Subgroup.center (Dq q)) : Set (Dq q)) := by
  intro h
  let S := Units.val '' ((Subgroup.center (Dq q)) : Set (Dq q))
  have hs : S ∈ 𝓝 (1 : Alg q) := by
    apply (QA.openEmbedding_val.isOpenMap _ h).mem_nhds
    exact ⟨1,(Subgroup.center _).one_mem,rfl⟩
  let f (t : ℚ_[q]) : Alg q := 1 + t • ⟨0,1,0,0⟩
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  obtain ⟨t, ht, x, hx, he⟩ : ∃ t, t ≠ 0 ∧ f t ∈ S := by
    have hf0 : f 0 = 1 := by simp only [f,zero_smul,add_zero]
    have hpre : f ⁻¹' S ∈ 𝓝[≠] 0 := mem_nhdsWithin_of_mem_nhds
      (hf.continuousAt.preimage_mem_nhds (by rwa [hf0]))
    have hh : ∀ᶠ t in 𝓝[≠] 0, t ≠ 0 ∧ f t ∈ S :=
      Filter.inter_mem self_mem_nhdsWithin hpre
    exact hh.exists
  have heq := congrArg (fun y : Dq q => y.val.imK) ((Subgroup.mem_center_iff.mp hx) (uniformizer q))
  change ((⟨0,0,1,0⟩ : Alg q) * x.val).imK = (x.val * (⟨0,0,1,0⟩ : Alg q)).imK at heq
  rw [he] at heq
  simp [f] at heq
  exact ht (by linear_combination -heq / 2)

end Dq

end

end

end OAI.NumberTheory.Transcendence.Modularity
