module

public import OAI.NumberTheory.Langlands.PlacesGalois
public import Mathlib.GroupTheory.Finiteness

import Mathlib.GroupTheory.FiniteAbelian.Basic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Parting.OneRoot

/-!
From conjugacy density to a finite set of power tests outside prescribed places.
-/

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Parting

open Set

variable {F : Type} [Field F] [NumberField F]

local notation "ι" => algebraMap F (AlgClosure F)

private theorem local_root (a : F) {n : ℕ} (hn : 0 < n)
    (v : FinPlace F) {x : v.Comp} (hx : x ^ n = algebraMap F _ a)
    (τ : AbsGal v.Comp) :
    ∃ r, r ^ n = ι a ∧ v.loc.galMap τ r = r := by
  let f := v.loc.bar
  let j := algebraMap v.Comp (AlgClosure v.Comp)
  let := f.toAlgebra
  have e : j x ^ n = f (ι a) := by
    rw [← map_pow, hx]
    exact (v.loc.commutes a).symm
  have hz : j x ∈ algebraicClosure (AlgClosure F) _ :=
    mem_algebraicClosure_iff.mpr <| IsAlgebraic.of_pow hn <|
      e.symm ▸ isAlgebraic_algebraMap (ι a)
  rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic (algebraicClosure _ _)] at hz
  obtain ⟨r, hr⟩ := hz
  change f r = j x at hr
  refine ⟨r, f.injective (by rw [map_pow, hr, e]), v.loc.bar.injective ?_⟩
  rw [v.loc.bar_galMap]
  change τ (f r) = f r
  rw [hr]
  exact τ.commutes x

omit [NumberField F] in
private theorem closed_root (a : F) {n : ℕ} (hn : 0 < n) :
    IsClosed {σ : AbsGal F | ∃ r, r ^ n = ι a ∧ σ r = r} := by
  have e : {σ : AbsGal F | ∃ r, r ^ n = ι a ∧ σ r = r} =
      ⋃ r ∈ (Polynomial.nthRootsFinset n (ι a) : Set _), {σ : AbsGal F | σ r = r} := by
    ext
    simp only [mem_ofPred, mem_iUnion, Finset.mem_coe, Polynomial.mem_nthRootsFinset hn,
      exists_prop]
  rw [e]
  exact (Finset.finite_toSet _).isClosed_biUnion fun r _ ↦
    (MulAction.stabilizer (AbsGal F) r).isClosed_of_isOpen
      (stabilizer_isOpen_of_isIntegral r)

variable (S : Set (Place F))
    (hd : Dense {σ : AbsGal F | ∃ v : FinPlace F, v.toPlace ∉ S ∧
      ∃ τ : AbsGal v.Comp, IsConj (v.loc.galMap τ) σ})
    {m : ℕ} (hm : 0 < m)
include hd hm

private theorem cofinite (a : Fˣ)
    (hl : ∀ v : FinPlace F, v.toPlace ∉ S →
      ∃ x : v.Comp, x ^ (2 * m) = algebraMap F _ a) :
    ∃ b : Fˣ, b ^ m = a := by
  have hn : 0 < 2 * m := by positivity
  have h : ∃ y, y ^ m = (a : F) := by
    apply power_descent a.ne_zero
    intro σ
    refine closure_minimal ?_ (closed_root (a : F) hn) (hd σ)
    rintro g ⟨v, hv, τ, hτ⟩
    obtain ⟨x, hx⟩ := hl v hv
    obtain ⟨r, hr, he⟩ := local_root (a : F) hn v hx τ
    obtain ⟨c, rfl⟩ := isConj_iff.mp hτ
    refine ⟨c r, by rw [← map_pow, hr, c.commutes], ?_⟩
    change c (v.loc.galMap τ (c.symm (c r))) = _
    rw [c.symm_apply_apply, he]
  obtain ⟨y, hy⟩ := h
  have ne : y ≠ 0 := by
    rintro rfl
    rw [zero_pow hm.ne'] at hy
    exact a.ne_zero hy.symm
  exact ⟨Units.mk0 y ne, Units.ext hy⟩

/-- Finite tests for the obstruction, on any finitely generated subgroup. -/
public theorem power_tests (U : Subgroup Fˣ) [Group.FG U] :
    ∃ T : Set (FinPlace F), T.Finite ∧ (∀ v ∈ T, v.toPlace ∉ S) ∧
      ∀ a ∈ U, (∀ v ∈ T, ∃ x : v.Comp, x ^ (2 * m) = algebraMap F _ a) →
        ∃ b : Fˣ, b ^ m = a := by
  let H := (powMonoidHom (α := U) (2 * m)).range
  have : H.FiniteIndex :=
    Subgroup.finiteIndex_range_powMonoidHom_of_fg U (by positivity)
  let vgood (v : FinPlace F) (a : Fˣ) :=
    ∃ x : v.Comp, x ^ (2 * m) = algebraMap F _ a
  let Bad (q : U ⧸ H) : Prop :=
    ∃ (y : U), (y : U ⧸ H) = q ∧ ∃ v : FinPlace F, v.toPlace ∉ S ∧ ¬ vgood v y
  have bad (q : {q // Bad q}) :
      ∃ v : FinPlace F, v.toPlace ∉ S ∧ ∀ z : U, (z : U ⧸ H) = q → ¬ vgood v z := by
    obtain ⟨y, hy, v, hv, h⟩ := q.property
    refine ⟨v, hv, ?_⟩
    rintro z hz ⟨x, hx⟩
    obtain ⟨c, hc⟩ := QuotientGroup.eq_iff_div_mem.mp (hy.trans hz.symm)
    have he : y = c ^ (2 * m) * z := (div_eq_iff_eq_mul).mp hc.symm
    subst y
    apply h
    refine ⟨algebraMap F _ (c : Fˣ) * x, ?_⟩
    rw [mul_pow, hx, ← map_pow, ← map_mul]
    rfl
  choose t ht hn using bad
  refine ⟨range t, finite_range _, forall_mem_range.mpr ht, fun a ha h ↦
    cofinite S hd hm a ?_⟩
  intro v hv
  by_contra hfail
  let y : U := ⟨a, ha⟩
  let q : {q // Bad q} := ⟨y, y, rfl, v, hv, hfail⟩
  exact hn q y rfl (h _ (mem_range_self q))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Parting
