module

public import Mathlib.LinearAlgebra.Eigenspace.Charpoly
public import OAI.NumberTheory.Transcendence.PeriodRelations.EffectivePlaces.FrobeniusModels
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Coh.CrystallineExtension
public import OAI.NumberTheory.Transcendence.PeriodRelations.CycleClass.Cohomology
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Pure weights under Frobenius

* `EffectivePlaces.PurePoly q i`: monic polynomial with rational coefficients and roots
  pure of weight i for q.
* `EffectivePlaces.Weighs`: property of the roots in any characteristic-zero field.
* `Coh.PureFrob`: Weil purity on smooth projectives. Travels along
  comparisons.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Polynomial

namespace OAI.NumberTheory.Transcendence.PeriodRelations
namespace EffectivePlaces

variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]

def PurePoly (q : ℕ) (i : ℤ) (f : Polynomial K) : Prop :=
  ∃ g : Polynomial ℚ, g.Monic ∧ g.map (algebraMap ℚ K) = f ∧
    ∀ x : ℂ, aeval x g = 0 → ‖x‖ ^ 2 = (q : ℝ) ^ i

def Weighs (q : ℕ) (i : ℤ) (x : K) : Prop :=
  ∃ h : x ∈ algebraicClosure ℚ K,
    ∀ σ : algebraicClosure ℚ K →+* ℂ, ‖σ ⟨x,h⟩‖ ^ 2 = (q : ℝ) ^ i

variable {q : ℕ} {i j : ℤ} {f : Polynomial K} {x y : K}

lemma purePoly_map_iff (σ : K →+* L) :
    PurePoly q i (f.map σ) ↔ PurePoly q i f := by
  unfold PurePoly
  have eq : algebraMap ℚ L = σ.comp (algebraMap ℚ K) := Subsingleton.elim _ _
  simp only [eq, ← map_map, (Polynomial.map_injective σ σ.injective).eq_iff]

lemma PurePoly.map (h : PurePoly q i f) (σ : K →+* L) : PurePoly q i (f.map σ) :=
  (purePoly_map_iff σ).mpr h
private def ratAlg (σ : K →+* L) : K →ₐ[ℚ] L :=
  ⟨σ, DFunLike.congr_fun (Subsingleton.elim (σ.comp (algebraMap ℚ K)) (algebraMap ℚ L))⟩

lemma PurePoly.weighs (h : PurePoly q i f) (hx : f.IsRoot x) : Weighs q i x := by
  obtain ⟨g,mg,rfl,hg⟩ := h
  rw [Polynomial.IsRoot, eval_map_algebraMap] at hx
  have a : x ∈ algebraicClosure ℚ K := mem_algebraicClosure_iff.mpr ⟨_,mg.ne_zero,hx⟩
  have r : aeval (⟨x,a⟩ : algebraicClosure ℚ K) g = 0 := by
    apply (show Function.Injective (algebraicClosure ℚ K).val from (algebraicClosure ℚ K).val.injective)
    rw [← aeval_algHom_apply, map_zero]
    exact hx
  refine ⟨a,fun σ => hg _ ?_⟩
  change aeval (ratAlg σ ⟨x,a⟩) g = 0
  rw [aeval_algHom_apply,r,map_zero]

local instance : Algebra.IsAlgebraic ℚ (algebraicClosure ℚ K) := by
  exact algebraicClosure.isAlgebraic ℚ K

lemma weighs_map_iff (σ : K →+* L) : Weighs q i (σ x) ↔ Weighs q i x := by
  have a (x : K) : σ x ∈ algebraicClosure ℚ L ↔ x ∈ algebraicClosure ℚ K := by
    rw [mem_algebraicClosure_iff, mem_algebraicClosure_iff]
    exact isAlgebraic_algHom_iff (ratAlg σ) σ.injective
  let f : algebraicClosure ℚ K →+* algebraicClosure ℚ L :=
    (σ.comp (algebraicClosure ℚ K).val.toRingHom).codRestrict _
      (fun x => (a x).mpr x.property)
  constructor
  · rintro ⟨h,H⟩
    refine ⟨(a x).mp h, fun g => ?_⟩
    let := f.toAlgebra
    let := g.toAlgebra
    have := Algebra.IsAlgebraic.tower_top (K := ℚ)
      (A := algebraicClosure ℚ L) (algebraicClosure ℚ K)
    let v : algebraicClosure ℚ L →ₐ[algebraicClosure ℚ K] ℂ := IsAlgClosed.lift
    rw [← show v _ = g _ from v.commutes _]
    exact H v.toRingHom
  · rintro ⟨h,H⟩; exact ⟨(a x).mpr h, fun g => H (g.comp f)⟩

namespace Weighs

lemma algebraic (h : Weighs q i x) : IsAlgebraic ℚ x :=
  mem_algebraicClosure_iff.mp h.choose

lemma map (h : Weighs q i x) (σ : K →+* L) : Weighs q i (σ x) :=
  (weighs_map_iff σ).mpr h

lemma norm_sq (h : Weighs q i x) (σ : K →+* ℂ) : ‖σ x‖ ^ 2 = (q : ℝ) ^ i :=
  h.choose_spec (σ.comp (algebraicClosure ℚ K).val.toRingHom)

lemma unique (h : Weighs q i x) (h' : Weighs q j x) (hq : 1 < q) : i = j :=
  (zpow_right_strictMono₀ (by exact_mod_cast hq : 1 < (q : ℝ))).injective <| by
    let σ := (IsAlgClosed.lift : algebraicClosure ℚ K →ₐ[ℚ] ℂ).toRingHom
    exact (h.choose_spec σ).symm.trans (h'.choose_spec σ)

lemma ne_zero (h : Weighs q i x) (hq : 0 < q) : x ≠ 0 := by
  rintro rfl
  let σ := (IsAlgClosed.lift : algebraicClosure ℚ K →ₐ[ℚ] ℂ).toRingHom
  have e : ‖σ 0‖ ^ 2 = (q : ℝ) ^ i := h.choose_spec σ
  simp at e
  exact (show 0 < (q : ℝ) ^ i from by positivity).ne e

lemma one : Weighs q 0 (1 : K) := by
  refine ⟨one_mem _, fun σ => ?_⟩
  change ‖σ 1‖ ^ 2 = _
  simp

lemma mul (h : Weighs q i x) (h' : Weighs q j y) (hq : 0 < q) : Weighs q (i+j) (x*y) := by
  refine ⟨mul_mem h.choose h'.choose, fun σ => ?_⟩
  change ‖σ (⟨x,h.choose⟩ * ⟨y,h'.choose⟩)‖ ^ 2 = _
  rw [map_mul,norm_mul,mul_pow,h.choose_spec,h'.choose_spec,zpow_add₀ (by positivity : (q:ℝ) ≠ 0)]

lemma inv (h : Weighs q i x) : Weighs q (-i) x⁻¹ := by
  refine ⟨inv_mem h.choose, fun σ => ?_⟩
  change ‖σ ⟨x,h.choose⟩⁻¹‖ ^ 2 = _
  rw [map_inv₀,norm_inv,inv_pow,h.choose_spec,zpow_neg]

lemma pow (h : Weighs q i x) (m : ℕ) : Weighs (q^m) i (x^m) := by
  refine ⟨pow_mem h.choose m, fun σ => ?_⟩
  change ‖σ (⟨x,h.choose⟩ ^ m)‖ ^ 2 = _
  rw [map_pow,norm_pow,pow_right_comm,h.choose_spec,Nat.cast_pow, ← zpow_natCast _ m, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast]

end Weighs

variable {M N : Type*} [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module L N]

lemma PurePoly.eigen [Module.Finite K M] {f : Module.End K M} (h : PurePoly q i f.charpoly)
    (hx : f.HasEigenvalue x) : Weighs q i x :=
  h.weighs ((Module.End.hasEigenvalue_iff_isRoot_charpoly ..).mp hx)

/- As in `Deep.Frob.Purity` (`IsBC.endo_charpoly`). -/
omit [CharZero K] [CharZero L] in
lemma bc_charpoly {σ : K →+* L} {u : M → N} (h : IsBC σ u)
    [Module.Finite K M] [Module.Finite L N] {f : Module.End K M} {g : Module.End L N}
    (e : ∀ x, u (f x) = g (u x)) : f.charpoly.map σ = g.charpoly := by
  let := σ.toAlgebra
  change IsBC (algebraMap K L) u at h
  have m : h.equiv.conj (f.baseChange L) = g := h.ext (by simp [e, IsBC.equiv_symm_apply])
  rw [← m, LinearEquiv.charpoly_conj, LinearMap.charpoly_baseChange]
  rfl

omit [CharZero K] [CharZero L] in
lemma bc_finite_iff {σ : K →+* L} {u : M → N} (h : IsBC σ u) :
    Module.Finite K M ↔ Module.Finite L N := by
  let := σ.toAlgebra
  change IsBC (algebraMap K L) u at h
  let b := Module.Free.chooseBasis K M
  let c := (b.baseChange L).map h.equiv
  constructor
  · intro; have := Module.Finite.finite_basis b; exact Module.Finite.of_basis c
  · intro; have := Module.Finite.finite_basis c; exact Module.Finite.of_basis b

end EffectivePlaces

open EffectivePlaces
namespace CycleClass.Coh

variable {k K L : Type} [Field k] [Field K] [CharZero K] [Field L] [CharZero L]

structure PureFrob (H : Coh k K) (p : ℕ) [Fact p.Prime] : Prop where
  finite {X : SchFT k} : SP X → ∀ i, Module.Finite K (H.g X i)
  pure {X : SchFT k} (hx : SP X) {n : ℕ} (hn : 0 < n)
    {f : X ⟶ X} (hf : IsFrob p n f) (i : ℤ) [Module.Finite K (H.g X i)] :
    PurePoly (p^n) i (H.pull f i).charpoly

variable {H : Coh k K} {J : Coh k L} {σ : K →+* L} {p : ℕ} [Fact p.Prime]

lemma PureFrob.eigen (h : H.PureFrob p) {X} (hx : SP X)
    {n} (hn : 0 < n) {f : X ⟶ X} (hf : IsFrob p n f) {i x}
    (eig : Module.End.HasEigenvalue (H.pull f i) x) : Weighs (p^n) i x :=
  have := h.finite hx i
  (h.pure hx hn hf i).eigen eig

lemma Ext.pureFrob_iff (e : H.Ext J σ SP) : H.PureFrob p ↔ J.PureFrob p := by
  constructor
  · intro h
    refine ⟨fun hx i => (bc_finite_iff (e.isBC hx i)).mp (h.finite hx i), ?_⟩
    intro X hx n hn f hf i _
    have := h.finite hx i
    rw [← bc_charpoly (e.isBC hx i) (e.pull hx hx f i)]
    exact (h.pure hx hn hf i).map σ
  · intro h
    refine ⟨fun hx i => (bc_finite_iff (e.isBC hx i)).mpr (h.finite hx i), ?_⟩
    intro X hx n hn f hf i _
    have := h.finite hx i
    rw [← purePoly_map_iff σ, bc_charpoly (e.isBC hx i) (e.pull hx hx f i)]
    exact h.pure hx hn hf i

end CycleClass.Coh
end OAI.NumberTheory.Transcendence.PeriodRelations
